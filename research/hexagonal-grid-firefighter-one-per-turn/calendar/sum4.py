def delay(S, F, a, b, p):
    # At second onset h <= b-T and h >= F-19.
    if b <= S and b - (b-a+1-(p+b)%2)//2 < F-19:
        return 10**6
    sums = [0, 0]
    prev = 0
    for s in range(-21, S + 1):
        c = (p+s) % 2
        T = (s-a+1-c)//2
        V = (s-b+c)//2
        if s < a:
            upper = 0
        else:
            if s < b:
                labelled = (3*s+2-T-(c if s > a else 0))//2 + c
            else:
                labelled = 2*s+2-T-V-max(0,F-38)
            band = s+1+c-T
            if s >= b:
                band += s+2-c-V
            upper = min(labelled, prev+band)
        sums[s % 2] += max(0, 22 + s - upper)
        prev = upper
    return 2*max(sums)


for S,F in [(21,0), (32,0), (48,0), (80,0), (80,40), (80,60)]:
    print(S, F, min((delay(S,F,a,b,p),a,b,p)
                    for a in range(S+2)
                    for b in range(a,S+2)
                    for p in range(2)))
