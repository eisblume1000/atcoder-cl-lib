;;;; graph.lisp --- 隣接リスト（forward star 方式、fixnum 専用）
;;;;
;;;; ・グローバルに 1 つだけ用意する方式
;;;; ・頂点番号は 0 〜 +g-size+ - 1 なら何でもよい（1-indexed のままで OK）
;;;; ・辺は「1 方向ぶん」を 1 本と数える。無向辺は g-add2 で 2 本使う
;;;;
;;;; ── 作る ──
;;;;   (g-init n)     頂点 0..n を辺なしにする（辺を足す前に必ず呼ぶ）
;;;;   (g-add u v)    有向辺 u → v を足す
;;;;   (g-add2 u v)   無向辺 u - v を足す（u → v と v → u）
;;;;
;;;; ── たどる（辺の番号 e を使う） ──
;;;;   (g-first u)    u から出る最初の辺の番号（なければ -1）
;;;;   (g-next e)     辺 e の次の辺の番号（なければ -1）
;;;;   (g-to e)       辺 e の行き先の頂点
;;;;
;;;;   (loop for e of-type fixnum = (g-first u) then (g-next e)
;;;;         while (>= e 0)
;;;;         do (let ((v (g-to e)))
;;;;              ...))
;;;;
;;;; ── たどる（辺の番号を隠す） ──
;;;;   (do-adj (v u) body...)   u の隣の頂点を v として、1 つずつ body を実行する
;;;;     (do-adj (v u)
;;;;       (when (= (aref dist v) -1) ...))
;;;;
;;;; ── 定番処理 ──
;;;;   (g-bfs n start)   start から各頂点への最短距離（通る辺の本数）の配列を返す
;;;;                     長さ n+1。たどり着けない頂点は -1
;;;;     (let ((dist (g-bfs n 1))) (aref dist k))
;;;;
;;;;   (grid-bfs h w si sj can-move)
;;;;                     h 行 w 列のグリッドで、(si, sj) から各マスへの最短距離の
;;;;                     2 次元配列（h x w）を返す。たどり着けないマスは -1。0-indexed
;;;;                     can-move は (lambda (i j ni nj) ...) で、(i,j) から隣の (ni,nj) へ
;;;;                     動けるなら真を返す関数。(ni,nj) がグリッド内であることは保証される
;;;;     例: 迷路（'#' が壁）
;;;;       (grid-bfs h w si sj (lambda (i j ni nj) (declare (ignore i j))
;;;;                             (char/= (aref g ni nj) #\#)))
;;;;
;;;; 仕組み ：*g-head*[u] = u から出る最後に足した辺の番号（なければ -1）
;;;;         *g-next*[e] = 同じ頂点から出る、1 つ前に足した辺の番号
;;;;         *g-to*[e]   = 辺 e の行き先
;;;;   つまり辺の番号をたどる連結リストを配列で作っている
;;;;   （足した順とは逆順にたどることになる）

(defconstant +g-size+ 1048576)          ; 頂点数・辺の本数（向きごと）の上限

(sb-ext:defglobal *g-head* (make-array +g-size+ :element-type 'fixnum))
(sb-ext:defglobal *g-next* (make-array +g-size+ :element-type 'fixnum))
(sb-ext:defglobal *g-to*   (make-array +g-size+ :element-type 'fixnum))
(sb-ext:defglobal *g-cnt* 0)            ; これまでに足した辺の本数

(declaim (type (simple-array fixnum (*)) *g-head* *g-next* *g-to*)
         (type fixnum *g-cnt*)
         (inline g-init g-add g-add2 g-first g-next g-to))

(defun g-init (n)
  (declare (type fixnum n))
  (fill *g-head* -1 :end (1+ n))
  (setf *g-cnt* 0))

(defun g-add (u v)
  (declare (type fixnum u v))
  (setf (aref *g-to* *g-cnt*) v
        (aref *g-next* *g-cnt*) (aref *g-head* u)
        (aref *g-head* u) *g-cnt*)
  (incf *g-cnt*))

(defun g-add2 (u v)
  (declare (type fixnum u v))
  (g-add u v)
  (g-add v u))

;;; ───────── たどる ─────────

(defun g-first (u)
  (declare (type fixnum u))
  (aref *g-head* u))

(defun g-next (e)
  (declare (type fixnum e))
  (aref *g-next* e))

(defun g-to (e)
  (declare (type fixnum e))
  (aref *g-to* e))

(defmacro do-adj ((v u) &body body)
  (let ((e (gensym "E")))
    `(loop for ,e of-type fixnum = (aref *g-head* ,u) then (aref *g-next* ,e)
           while (>= ,e 0)
           do (let ((,v (aref *g-to* ,e)))
                (declare (type fixnum ,v))
                ,@body))))

;;; ───────── 定番処理 ─────────
;;; キューは queue.lisp を使わず中で用意する（graph.lisp だけで動くように）

(defun g-bfs (n start)
  (declare (type fixnum n start))
  (let ((dist (make-array (1+ n) :element-type 'fixnum :initial-element -1))
        (que (make-array (1+ n) :element-type 'fixnum)) ; 各頂点は 1 回しか入らない
        (head 0)
        (tail 0))
    (declare (type (simple-array fixnum (*)) dist que)
             (type fixnum head tail))
    (setf (aref dist start) 0
          (aref que tail) start)
    (incf tail)
    (loop while (< head tail) do
      (let ((u (aref que head)))
        (declare (type fixnum u))
        (incf head)
        (do-adj (v u)
          (when (= (aref dist v) -1)             ; まだ距離が決まっていない
            (setf (aref dist v) (1+ (aref dist u))
                  (aref que tail) v)
            (incf tail)))))
    dist))

(defun grid-bfs (h w si sj can-move)
  (declare (type fixnum h w si sj)
           (type function can-move))
  (let ((dist (make-array (list h w) :element-type 'fixnum :initial-element -1))
        (que (make-array (* h w) :element-type 'fixnum)) ; マス (i,j) を i*w+j で入れる
        (head 0)
        (tail 0))
    (declare (type (simple-array fixnum (* *)) dist)
             (type (simple-array fixnum (*)) que)
             (type fixnum head tail))
    (setf (aref dist si sj) 0
          (aref que tail) (+ (* si w) sj))
    (incf tail)
    (loop while (< head tail) do
      (multiple-value-bind (i j) (floor (aref que head) w)
        (declare (type fixnum i j))
        (incf head)
        (flet ((try (ni nj)
                 (declare (type fixnum ni nj))
                 (when (and (<= 0 ni) (< ni h) (<= 0 nj) (< nj w)
                            (= (aref dist ni nj) -1)
                            (funcall can-move i j ni nj))
                   (setf (aref dist ni nj) (1+ (aref dist i j))
                         (aref que tail) (+ (* ni w) nj))
                   (incf tail))))
          (try (1- i) j)
          (try (1+ i) j)
          (try i (1- j))
          (try i (1+ j)))))
    dist))

;;; ↑graph.lisp----------------------------------------------------------------
