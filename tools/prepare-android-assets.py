#!/usr/bin/env python3
"""Кладёт файлы игры в android/app/src/main/assets/ для сборки APK.
Шрифты Google Fonts скачиваются и встраиваются, чтобы игра выглядела так же и без сети
(если скачать не вышло — остаётся ссылка на сеть, игра всё равно работает).
Запуск: python3 tools/prepare-android-assets.py"""
import os,re,shutil,urllib.request
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
A=os.path.join(R,'android','app','src','main','assets')
shutil.rmtree(A,ignore_errors=True);os.makedirs(os.path.join(A,'fonts'))
for f in os.listdir(R):
    if f.endswith('.js') and f!='sw.js':shutil.copy(os.path.join(R,f),A)
shutil.copytree(os.path.join(R,'icons'),os.path.join(A,'icons'))
s=open(os.path.join(R,'index.html'),encoding='utf-8').read()
# Сервис-воркер в приложении не нужен (всё и так внутри APK) и мешал бы обновлениям.
s=re.sub(r"if\('serviceWorker' in navigator[^\n]*\n",'',s)
s=s.replace('<link rel="manifest" href="manifest.webmanifest">','')
UA='Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Mobile Safari/537.36'
def get(u):return urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':UA}),timeout=30).read()
m=re.search(r'<link rel="stylesheet" href="(https://fonts\.googleapis\.com/[^"]+)">',s)
if m:
    try:
        css=get(m.group(1).replace('&amp;','&')).decode()
        n=[0]
        def loc(u):
            n[0]+=1;name=f'f{n[0]}.woff2';open(os.path.join(A,'fonts',name),'wb').write(get(u.group(1)));return f'url({name})'
        css=re.sub(r'url\((https://fonts\.gstatic\.com/[^)]+)\)',loc,css)
        open(os.path.join(A,'fonts','fonts.css'),'w',encoding='utf-8').write(css)
        s=s.replace(m.group(0),'<link rel="stylesheet" href="fonts/fonts.css">')
        s=re.sub(r'<link rel="preconnect"[^>]*>\n?','',s)
        print('шрифты встроены:',n[0],'файлов')
    except Exception as e:print('шрифты не скачались, оставляю сетевую ссылку:',e)
open(os.path.join(A,'index.html'),'w',encoding='utf-8').write(s)
tot=sum(os.path.getsize(os.path.join(d,f)) for d,_,fs in os.walk(A) for f in fs)
print('assets:',A,tot//1024,'КБ')
