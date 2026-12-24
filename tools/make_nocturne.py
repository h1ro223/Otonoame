import mido,random,math,base64,sys
from compose_songs import smf,fix
R=random.Random(9)
m=mido.MidiFile('out.midi');TPQ=m.ticks_per_beat
def tr(t):
    a=0;on={};L=[]
    for e in t:
        a+=e.time
        if e.type=='note_on' and e.velocity:on.setdefault(e.note,[]).append(a)
        elif e.type in('note_on','note_off') and on.get(e.note):s=on[e.note].pop(0);L.append([s/TPQ,a/TPQ,e.note])
    return sorted(L)
U,Lo=[tr(t) for t in m.tracks if any(e.type=='note_on' for e in t)]
bar=lambda b:.5+(b-1)*6            # 小節の頭（4分音符単位）
C0=bar(32);END=max(x[1] for x in U+Lo)
B33=210.5
if __name__=='__main__' and '--dump' in sys.argv:
    print(C0,END); print([x for x in U if x[0]>=C0-3]); print([x for x in Lo if x[0]>=C0-3]); sys.exit()
CAD=C0+7                            # カデンツァの細かい音の始まり
# ---- テンポ（1 = 4分音符あたり57） ----
def fac(q):
    if q<.5:return .8
    if q>=C0:
        if q<CAD-3:return .78                       # ff の和音
        if q<CAD:return .72
        if q<B33:
            x=(q-CAD)/(B33-CAD)                     # ゆっくり→速く→ゆっくり
            return .8+1.15*math.sin(math.pi*min(1,x*1.02))**.8 if x<.86 else max(.55,.95-(x-.86)*3.2)
        x=(q-B33)/(END-B33);return .86-.36*x
    b=int((q-.5)//6)+1;x=((q-.5)%6)/6;p=((b-1)%4+x)/4   # 4小節フレーズ
    f=.93+.13*math.sin(math.pi*p)
    f*=1-.10*max(0,(x-.8)/.2)                          # 小節の終わりで少しためる
    if b%4==0:f*=1-.22*max(0,(x-.6)/.4)
    if x<.08:f*=.93
    if b in(10,18):f*=.92-.12*x
    if b in(12,20):f*=1-.25*x
    if b in(25,26):f*=.97
    if b in(27,28):f*=.92
    if b==30:f=.95+.15*x
    if b==31:f=1.2-.25*max(0,(x-.6)/.4)*2
    return f
step=1/48;T=[0]
while len(T)*step<END+2:
    q=(len(T)-1)*step;T.append(T[-1]+60/57/fac(q)*step)
tt=lambda q:T[int(q/step)]+(q/step-int(q/step))*(T[int(q/step)+1]-T[int(q/step)])
V=[0,60,65,66,72,60,67,68,74,57,50,76,66,61,69,64,76,59,53,78,66,61,72,66,80,59,54,47,50,58,74,92,100,40,31]
def dyn(q):
    if q<.5:return 56
    if q>=CAD-.01 and q<B33:
        x=(q-CAD)/(B33-CAD);return 56+34*math.sin(math.pi*min(1,x*1.05))**1.2-14*x
    if q>=B33:return 42-14*(q-B33)/(END-B33)
    b=min(32,int((q-.5)//6)+1);x=((q-.5)%6)/6
    v=V[b]*(1-x)+(V[b]*.45+(V[b+1] if b<32 else 100)*.55)*x if b<32 else V[32]
    if b in(6,14,22):v+=10*math.sin(math.pi*x)
    return v+4*math.sin(math.pi*x)
ev=[]
def put(L,h):
    by={}
    for x in L:by.setdefault(round(x[0]*96),[]).append(x)
    for k,g in sorted(by.items()):
        g.sort(key=lambda x:x[2]);j=R.gauss(0,.005)-(.012 if h else 0)
        for i,(a,b,p) in enumerate(g):
            v=dyn(a);top=i==len(g)-1
            if h:
                v+=(p-74)*.32+(0 if top else -(6 if p+12==g[-1][2] else 13))
                if b-a<.2 and not CAD<=a<B33:v-=7
                if abs((a-.5)%1.5)<.01:v+=3
                en=tt(b)+.03
            else:
                bass=abs((a-.5)%1.5)<.01 and len(g)==1
                v=v*(.80 if bass else .56)+(4 if bass else 0);en=tt(b)
                if a>=C0 and a<B33:v=dyn(C0)*.62+i*2
            st=max(0,tt(a)+j+i*(.012 if len(g)>1 else 0));ev.append([st,max(st+.06,en),p,int(max(16,min(118,v+R.gauss(0,1.8)))),h])
put(U,1);put(Lo,0)
# ---- ペダル（左手の低音ごとに踏みかえる） ----
ch=[0.5+1.5*i for i in range(int((C0-.5)/1.5))]
for b in(12,20):
    ch+=[bar(b)+3+.5*i for i in range(1,6)]
ch+=[C0,CAD+(B33-CAD)*.45,CAD+(B33-CAD)*.72,B33-1,B33-.5]+[B33+1.5*i for i in range(6)]
ped=[]
for q in sorted(set(ch)):ped+=[(max(0,tt(q)-.01),0),(tt(q)+.08,1)]
ped.append((tt(END)+2.5,0))
ev=fix(ev);b=smf(ev,ped)
open('nocturne.mid','wb').write(b)
print(len(ev),'notes',round(max(e[1] for e in ev)-min(e[0] for e in ev),1),'sec','b64',len(b)*4//3,'cad',round(tt(CAD),1),round(tt(B33),1))
open('nocturne.b64','w').write(base64.b64encode(b).decode())
