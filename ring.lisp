;;;; ring.lisp --- 環状（輪・周期）の処理のための小さな道具とテンプレート
;;;;
;;;; 位置はすべて 0-indexed（0 .. n-1）で扱う。
;;;; 1-indexed の入力は、読んだ直後に (1- x) で 0-indexed に直しておくと間違えにくい。
;;;;
;;;; ════════════════════════════════════════════════════════════════
;;;; 位置の移動
;;;; ════════════════════════════════════════════════════════════════
;;;;   (ring-next i n)      i の次      (n-1 の次は 0)
;;;;   (ring-prev i n)      i の前      (0 の前は n-1)
;;;;   (ring-add i k n)     i から k 進んだ位置。k は負でも、10^18 のように大きくてもよい
;;;;   (ring-dist i j n)    輪の上での i と j の距離（近いほう回り）
;;;;
;;;;   どれも中身は CL の mod。CL の mod は「割る数と同じ符号」の余りを返すので、
;;;;   (mod -1 5) = 4 になる（C++ の % のように -1 にはならない）。
;;;;   rem を使うと C++ と同じく負になるので、輪では必ず mod を使う。
;;;;
;;;; ════════════════════════════════════════════════════════════════
;;;; 回転
;;;; ════════════════════════════════════════════════════════════════
;;;;   (ring-rotated-ref b i k)   b を時計回りに k 回回したあと、i 番目に来る値
;;;;                              （元の (i - k) 番目。1 回回すと i 番目が i+1 番目へ移る向き）
;;;;
;;;; ════════════════════════════════════════════════════════════════
;;;; 2 周ぶんにのばす
;;;; ════════════════════════════════════════════════════════════════
;;;;   (ring-double a)            a を 2 つつなげた配列（長さ 2n）
;;;;                              輪の「i 番目から長さ len (<= n) の区間」が、
;;;;                              ただの区間 [i, i+len) として扱える
;;;;   (ring-prefix-sum a)        2 周ぶんの累積和 S（長さ 2n+1）。S[0] = 0
;;;;   (ring-arc-sum s i len)     i 番目から len 個の和（len <= n）
;;;;
;;;; ════════════════════════════════════════════════════════════════
;;;; グリッドの外周
;;;; ════════════════════════════════════════════════════════════════
;;;;   (grid-outer-ring h w)      外周のマスを時計回り（左上から右へ）に並べた配列
;;;;                              中身は i*w + j に詰めた番号。(floor k w) で (values i j)
;;;;                              外周を「長さ 2(h+w)-4 の輪」として扱える
;;;;
;;;; ════════════════════════════════════════════════════════════════
;;;; よくある形（テンプレート）
;;;; ════════════════════════════════════════════════════════════════
;;;;
;;;; ① 回し方を全部試す（ABC490 B）
;;;;    回し方は 0 .. n-1 回の n 通りしかない。n^2 が間に合えば全探索
;;;;    (loop for k from 0 below n
;;;;          maximize (loop for i from 0 below n
;;;;                         count (= (aref a i) (ring-rotated-ref b i k))))
;;;;
;;;; ② 巨大な回数・時刻を 1 周に縮める（ABC281 C Circular Playlist）
;;;;    1 周の長さ（合計）を total とすると、T 回目は (mod T total) 回目と同じ。
;;;;    縮めてから、1 周の中で普通に探す（累積和＋二分探索、または前から引いていく）
;;;;    (let ((tt (mod big-t total))) ...)
;;;;
;;;; ③ 文字をずらす（ABC232 B Caesar Cipher）
;;;;    a..z を 0..25 の輪と見る。ずらす量は 0..25 の 26 通りしかない
;;;;    (code-char (+ 97 (ring-add (- (char-code c) 97) k 26)))
;;;;
;;;; ④ グリッドの外周を回す（ABC309 B Rotate）
;;;;    外周の番号を grid-outer-ring で輪にしてから、値を 1 つずつずらす
;;;;    (let* ((ring (grid-outer-ring n n)) (m (length ring))
;;;;           (vals (map 'vector (lambda (k) (multiple-value-bind (i j) (floor k n)
;;;;                                            (aref a i j)))
;;;;                      ring)))
;;;;      (loop for p from 0 below m
;;;;            do (multiple-value-bind (i j) (floor (aref ring p) n)
;;;;                 (setf (aref a i j) (aref vals (ring-prev p m))))))   ; 時計回りに 1 つ

(declaim (inline ring-next ring-prev ring-add ring-dist
                 ring-rotated-ref ring-arc-sum))

(defun ring-next (i n)
  (declare (type fixnum i n))
  (let ((j (1+ i)))
    (if (= j n) 0 j)))

(defun ring-prev (i n)
  (declare (type fixnum i n))
  (if (= i 0) (1- n) (1- i)))

(defun ring-add (i k n)
  (declare (type fixnum i k n))
  (mod (+ (mod i n) (mod k n)) n))      ; 先に mod を取るので、k が巨大でもあふれない

(defun ring-dist (i j n)
  (declare (type fixnum i j n))
  (let ((d (mod (- i j) n)))
    (declare (type fixnum d))
    (min d (- n d))))

(defun ring-rotated-ref (b i k)
  (declare (type (simple-array fixnum (*)) b) (type fixnum i k))
  (aref b (mod (- i k) (length b))))

(defun ring-double (a)
  (declare (type (simple-array fixnum (*)) a))
  (let* ((n (length a))
         (d (make-array (* 2 n) :element-type 'fixnum)))
    (replace d a)
    (replace d a :start1 n)
    d))

(defun ring-prefix-sum (a)
  (declare (type (simple-array fixnum (*)) a))
  (let* ((n (length a))
         (s (make-array (1+ (* 2 n)) :element-type 'fixnum :initial-element 0)))
    (loop for i of-type fixnum from 0 below (* 2 n)
          do (setf (aref s (1+ i)) (+ (aref s i) (aref a (mod i n)))))
    s))

(defun ring-arc-sum (s i len)
  (declare (type (simple-array fixnum (*)) s) (type fixnum i len))
  (- (aref s (+ i len)) (aref s i)))

(defun grid-outer-ring (h w)
  (declare (type fixnum h w))
  ;; 上の辺（左→右）、右の辺（上→下）、下の辺（右→左）、左の辺（下→上）
  (let ((res (make-array 0 :element-type 'fixnum :adjustable t :fill-pointer 0)))
    (flet ((add (i j) (vector-push-extend (+ (* i w) j) res)))
      (cond ((= h 1) (loop for j from 0 below w do (add 0 j)))
            ((= w 1) (loop for i from 0 below h do (add i 0)))
            (t
             (loop for j from 0 below w do (add 0 j))
             (loop for i from 1 below h do (add i (1- w)))
             (loop for j from (- w 2) downto 0 do (add (1- h) j))
             (loop for i from (- h 2) downto 1 do (add i 0)))))
    (coerce res '(simple-array fixnum (*)))))

;;; ↑ring.lisp----------------------------------------------------------------
