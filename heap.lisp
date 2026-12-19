;;;; heap.lisp --- 最小ヒープ（優先度付きキュー、fixnum 専用）
;;;;
;;;; ・グローバルに 1 つだけ用意する方式
;;;; ・一番小さい値をすばやく取り出せる。最大がほしいときは -x を入れる
;;;;
;;;;   (h-init)        空にする
;;;;   (h-push x)      x を入れる                 O(log N)
;;;;   (h-top)         最小値を返す（取り出さない） O(1)
;;;;   (h-pop)         最小値を取り出して返す       O(log N)
;;;;   (h-empty-p)     空なら t
;;;;   (h-size)        入っている個数
;;;;
;;;; しくみ：完全二分木を配列に詰めて持つ（1-indexed）
;;;;   i 番目の親は floor(i/2)、子は 2i と 2i+1
;;;;   「親 ≤ 子」を常に保つので、根 *h*[1] が最小になる

(defconstant +h-size+ 1048576)

(sb-ext:defglobal *h* (make-array (1+ +h-size+) :element-type 'fixnum))
(sb-ext:defglobal *h-n* 0)              ; 入っている個数

(declaim (type (simple-array fixnum (*)) *h*)
         (type fixnum *h-n*)
         (inline h-init h-push h-top h-pop h-empty-p h-size))

(defun h-init ()
  (setf *h-n* 0))

(defun h-push (x)
  (declare (type fixnum x))
  ;; 末尾に置いて、親より小さい間は上へ移動する
  (let ((i (incf *h-n*)))
    (declare (type fixnum i))
    (loop while (and (> i 1)
                     (< x (aref *h* (ash i -1))))
          do (setf (aref *h* i) (aref *h* (ash i -1))
                   i (ash i -1)))
    (setf (aref *h* i) x)))

(defun h-top ()
  (aref *h* 1))

(defun h-pop ()
  ;; 根を取り出し、末尾の値を根に置いて、子より大きい間は下へ移動する
  (let ((top (aref *h* 1))
        (x (aref *h* *h-n*))
        (i 1))
    (declare (type fixnum top x i))
    (decf *h-n*)
    (loop
      (let ((c (* 2 i)))                ; 左の子
        (declare (type fixnum c))
        (when (> c *h-n*) (return))
        (when (and (< c *h-n*)          ; 右の子があって、そちらが小さければ右
                   (< (aref *h* (1+ c)) (aref *h* c)))
          (incf c))
        (when (<= x (aref *h* c)) (return))
        (setf (aref *h* i) (aref *h* c)
              i c)))
    (setf (aref *h* i) x)
    top))

(defun h-empty-p ()
  (zerop *h-n*))

(defun h-size ()
  *h-n*)

;;; ↑fheap.lisp----------------------------------------------------------------
