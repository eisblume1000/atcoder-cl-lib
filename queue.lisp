;;;; queue.lisp --- BFS 用のキューと両端キュー（fixnum 専用）
;;;;
;;;; ・グローバルに 1 つずつ用意する方式（複数同時には使えない）
;;;; ・中身は fixnum のみ。グリッドの (i, j) は q-push-ij / q-pop-ij で
;;;;   1 つの整数 i*W+j に詰めて入れる
;;;; ・はみ出しチェックはしていない。容量は下の「容量の目安」を参照
;;;;
;;;; 容量の目安（+q-size+ = 2^20 = 約 105 万）
;;;; ・普通の BFS：各頂点は 1 回しか push しないので「頂点数」あれば足りる
;;;;   （500x500 グリッドで 25 万、N ≤ 2*10^5 のグラフで 20 万）
;;;; ・0-1 BFS：同じ頂点を何回か push しうるので「辺の数」くらい必要
;;;;   前にも後ろにも最大 +q-size+ 回まで push できる

(defconstant +q-size+ 1048576)

;;; ----------------------------------------------------------------
;;; キュー（普通の BFS 用）
;;;   (q-init)          空にする（BFS を始める前に必ず呼ぶ）
;;;   (q-push x)        末尾に x を入れる
;;;   (q-pop)           先頭を取り出して返す
;;;   (q-front)         先頭を取り出さずに返す
;;;   (q-empty-p)       空なら t
;;;   (q-push-ij i j w) グリッドのマス (i, j) を入れる（w は列数）
;;;   (q-pop-ij w)      取り出して (values i j) で返す
;;; ----------------------------------------------------------------

(sb-ext:defglobal *q* (make-array +q-size+ :element-type 'fixnum))
(sb-ext:defglobal *q-head* 0)
(sb-ext:defglobal *q-tail* 0)

(declaim (type (simple-array fixnum (*)) *q*)
         (type fixnum *q-head* *q-tail*)
         (inline q-init q-push q-pop q-front q-empty-p q-push-ij q-pop-ij))

(defun q-init ()
  (setf *q-head* 0
        *q-tail* 0))

(defun q-push (x)
  (declare (type fixnum x))
  (setf (aref *q* *q-tail*) x)
  (incf *q-tail*))

(defun q-pop ()
  (prog1 (aref *q* *q-head*)
    (incf *q-head*)))

(defun q-front ()                      ; 先頭を取り出さずに見る
  (aref *q* *q-head*))

(defun q-empty-p ()
  (= *q-head* *q-tail*))

(defun q-push-ij (i j w)
  (declare (type fixnum i j w))
  (q-push (+ (* i w) j)))

(defun q-pop-ij (w)
  (declare (type fixnum w))
  (floor (q-pop) w))                    ; floor は (values 商 余り) = (values i j)

;;; ----------------------------------------------------------------
;;; 両端キュー（0-1 BFS 用）
;;;   (dq-init)          空にする
;;;   (dq-push-front x)  先頭に x を入れる（コスト 0 の辺）
;;;   (dq-push-back x)   末尾に x を入れる（コスト 1 の辺）
;;;   (dq-pop-front)     先頭を取り出して返す
;;;   (dq-pop-back)      末尾を取り出して返す
;;;   (dq-front)         先頭を取り出さずに返す
;;;   (dq-back)          末尾を取り出さずに返す
;;;   (dq-empty-p)       空なら t
;;;
;;; 配列の真ん中（+q-size+ の位置）から始めて、前にも後ろにも伸ばす
;;; ----------------------------------------------------------------

(sb-ext:defglobal *dq* (make-array (* 2 +q-size+) :element-type 'fixnum))
(sb-ext:defglobal *dq-head* +q-size+)
(sb-ext:defglobal *dq-tail* +q-size+)

(declaim (type (simple-array fixnum (*)) *dq*)
         (type fixnum *dq-head* *dq-tail*)
         (inline dq-init dq-push-front dq-push-back
                 dq-pop-front dq-pop-back dq-front dq-back dq-empty-p))

(defun dq-init ()
  (setf *dq-head* +q-size+
        *dq-tail* +q-size+))

(defun dq-push-front (x)
  (declare (type fixnum x))
  (decf *dq-head*)
  (setf (aref *dq* *dq-head*) x))

(defun dq-push-back (x)
  (declare (type fixnum x))
  (setf (aref *dq* *dq-tail*) x)
  (incf *dq-tail*))

(defun dq-pop-front ()
  (prog1 (aref *dq* *dq-head*)
    (incf *dq-head*)))

(defun dq-pop-back ()
  (decf *dq-tail*)
  (aref *dq* *dq-tail*))

(defun dq-front ()
  (aref *dq* *dq-head*))

(defun dq-back ()
  (aref *dq* (1- *dq-tail*)))

(defun dq-empty-p ()
  (= *dq-head* *dq-tail*))

;;; ↑queue.lisp  ----------------------------------------------------------------

