#!/usr/bin/env python3
"""Exact rest-state proof for the six-period seed."""
from collections import deque,Counter
from functools import cache
import json
from pathlib import Path
A=(3,5,6,7,8,12)
L=25
R=6
Z=(0,)*len(A)
# mixed-radix representatives. No reliance on the search program.
REP=[44115,38439,33394,27780,21915,16771,11004]


def vec(idx):
    out=[]
    for p in A:
        idx,x=divmod(idx,p)
        out.append(x)
    if idx:
        raise ValueError('invalid mixed radix code')
    return tuple(out)

def number(s):
    t=0
    for p,x in reversed(list(zip(A,s))):
        t=p*t+x
    return t

def require(b,*detail):
    if not b:raise ArithmeticError(detail)

def advance(s,i):
    if i is not None:
        require(s[i]==0,s,i)
    return tuple(p-1 if j==i else max(0,t-1) for j,(p,t) in enumerate(zip(A,s)))

def proof():
    q=deque([Z])
    reachable={Z}
    holes=set()
    edges={}
    skip={}
    while q:
        s=q.popleft()
        edges[s]={i:advance(s,i) for i,r in enumerate(s) if r==0}
        skip[s]=advance(s,None)
        holes.add(skip[s])
        for y in (skip[s],*edges[s].values()):
            if y not in reachable:
                reachable.add(y)
                q.append(y)
    order=[]
    indeg=Counter(y for d in edges.values() for y in d.values())
    q.extend(s for s in reachable if not indeg[s])
    while q:
        s=q.popleft()
        order.append(s)
        for y in edges[s].values():
            indeg[y]-=1
            if not indeg[y]:
                q.append(y)
    require(len(order)==len(reachable),"busy cycle")
    potential={s:0 for s in holes}
    turns=0
    while True:
        turns+=1
        weight=dict(potential)
        for s in order:
            require(s in weight,"no predecessor",s)
            for y in edges[s].values():
                weight[y]=max(weight.get(y,0),weight[s]+1)
        nxt=dict(potential)
        for s,h in skip.items():
            nxt[h]=max(nxt[h],weight[s]+1-L)
        require(max(nxt.values())<=R,"excess past proposed range")
        if nxt==potential:break
        potential=nxt
    # A local certificate for all holes, even in a two-sided schedule.
    for s in reachable:
        require(weight[s]<=weight[skip[s]]+L-1,s)
        require(0<=weight[skip[s]]<=R,s)
        for y in edges[s].values():require(weight[y]>=weight[s]+1,s,y)
    reps=list(map(vec,REP))
    require(all(s in holes and potential[s]==i for i,s in enumerate(reps)),"representatives")
    words=[]
    for p,start in enumerate(reps):
        row=[]
        prev={start:''}
        for s in order:
            if s not in prev:continue
            for i,y in edges[s].items():
                if weight[y]==weight[s]+1 and y not in prev:
                    prev[y]=prev[s]+str(i)
        for r,goal in enumerate(reps):
            opts=[w+'.' for s,w in prev.items() if skip[s]==goal and len(w)+1==L+r-p]
            word=min(opts)
            u=start
            for c in word:u=advance(u,None if c=='.' else int(c))
            require(u==goal,(p,r))
            row.append(word)
        words.append(row)
    print('reachable',len(reachable),'post-hole',len(holes),'busy edges',sum(map(len,edges.values())))
    print('post-hole weight',sorted(Counter(potential.values()).items()),'rounds',turns)
    print('all weights',sorted(Counter(weight.values()).items()))
    print('representatives',reps)
    print('words',len(words)**2,sum(len(s) for row in words for s in row))
    print('corner 0->6',words[0][-1])
    print('corner 6->0',words[-1][0])
    return {'periods':A,'representatives':reps,'words':words,
            'progress':sorted((number(k),w) for k,w in weight.items()),
            'nonzero_holes':sorted((number(k),w) for k,w in potential.items() if w)}


if __name__=='__main__':
    result=proof()
    Path(__file__).with_name('seed.json').write_text(json.dumps(result,separators=(',',':')),encoding="utf-8")

