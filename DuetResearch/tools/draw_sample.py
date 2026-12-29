"""DU-014: draw the stratified sample. Reads only inventories (number, kind, page, printed citations, Lean names); no class column is read.
Run from a checkout of commit 466cb65: python3 draw_sample.py REPO > sample.csv"""
import csv,sys,random
R=sys.argv[1]; SEED=20261229
F=[('14','handover/cc-090/STAR-14-INVENTORY.csv',11),('20','handover/cc-120/STAR-20-INVENTORY.csv',13),('21','handover/cc-120/STAR-21-INVENTORY.csv',11),
('22','handover/cc-142/STAR-22-INVENTORY.csv',17),('23','handover/cc-167/STAR-23-INVENTORY.csv',16),('24','handover/star24/STAR-24-INVENTORY.csv',16),('25','handover/star25/STATEMENT-FIDELITY.csv',16)]
rng=random.Random(SEED); w=csv.writer(sys.stdout); w.writerow(['sample_id','stratum','stratum_size','number','page']); i=0
for k,f,n in F:
    p=[x for x in csv.DictReader(open(f'{R}/{f}',encoding='utf-8')) if x['kind']=='proposition']
    for x in sorted(rng.sample(range(len(p)),n)):
        i+=1; w.writerow([f'B{i:03d}','∗'+k,len(p),p[x]['number'],p[x]['page']])
