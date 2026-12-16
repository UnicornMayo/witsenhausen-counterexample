from integral import *
def shaped(x,y):
 a=phi(x/5)/5;b=phi(y/5)/5;q=Q(x/5)-Q(y/5)
 u=25*(a-b)/q
 m=[R(1),R(0)]
 for j in range(1,6):m.append(25*((a*(x-u)**j-b*(y-u)**j)/q+j*m[j-1])-u*m[j])
 return m
