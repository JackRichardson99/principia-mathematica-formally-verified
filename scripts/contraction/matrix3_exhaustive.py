import itertools,sys
n=int(sys.argv[1]); V=range(n)
found=0
for D in [set(c) for k in range(1,n) for c in itertools.combinations(V,k)]:
  if 0 not in D: continue
  for ng in itertools.product(V,repeat=n):
    for dt in itertools.product(V,repeat=n*n):
      d=lambda a,b:dt[a*n+b]
      im=lambda a,b:d(ng[a],b)
      ok=True
      # mp
      for a in V:
        for b in V:
          if im(a,b) in D and a in D and b not in D: ok=False;break
        if not ok:break
      if not ok:continue
      if not any(im(d(a,a),a) not in D for a in V): continue
      if any(im(q,d(p,q)) not in D for p in V for q in V):continue
      if any(im(d(p,q),d(q,p)) not in D for p in V for q in V):continue
      if any(im(d(p,d(q,r)),d(q,d(p,r))) not in D for p in V for q in V for r in V):continue
      if any(im(im(q,r),im(d(p,q),d(p,r))) not in D for p in V for q in V for r in V):continue
      print(D,ng,dt); found+=1
      pass
