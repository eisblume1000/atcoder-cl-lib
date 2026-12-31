;;;; graph.lisp --- 隣接リスト（forward star 方式、fixnum 専用）
;;;;
;;;; ・グローバルに 1 つだけ用意する方式
;;;; ・頂点番号は 0 〜 +g-size+ - 1 なら何でもよい（1-indexed のままで OK）
;;;; ・辺は「1 方向ぶん」を 1 本と数える。無向辺は g-add2 で 2 本使う
;;;;
;;;;   (g-init n)     頂点 0..n を辺なしにする（辺を足す前に必ず呼ぶ）
;;;;   (g-add u v)    有向辺 u → v を足す
;;;;   (g-add2 u v)   無向辺 u - v を足す（u → v と v → u）
;;;;
;;;; 頂点 u から出る辺をたどる書き方：
;;;;   (loop for e of-type fixnum = (aref *g-head* u) then (aref *g-next* e)
;;;;         while (>= e 0)
;;;;         do (let ((v (aref *g-to* e)))
;;;;              ...))
;;;;
;;;; しくみ：*g-head*[u] = u から出る最後に足した辺の番号（なければ -1）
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
         (inline g-init g-add g-add2))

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

;;; ↑graph.lisp----------------------------------------------------------------


(defun g-add2 (u v)
  (declare (type fixnum u v))
  (g-add u v)
  (g-add v u))
