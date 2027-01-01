module
public import Resonant.Reference.Sample
public import Resonant.Reference.Truncate

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {W : Coeff N} {l : ℕ}


def value (W : Coeff N) (x : E N) (s : ℝ) := fun i => W i x s

def verticalSeq (W : Coeff N) (x : E N) (s : ℝ) := fun i => rd (W i) 2 x s

def middleSeq (ρ : Field N) (W : Coeff N) (x : E N) (s : ℝ) :=
  fun i => mixed ρ (W i) x s

def horizontalSeq (W : Coeff N) (x : E N) (s : ℝ) := fun i => slow (W i) x s

lemma Inner.ident (hw : Inner v d O S ρ p q W) (hx : x ∈ O) (s : ℝ) :
    conv (value W x s) - verticalSeq W x s =
      initial ((q x*s)^2) + delay (middleSeq ρ W x s + initial (Lap d.p x)) +
        delay (delay (horizontalSeq W x s)) := by
  ext j
  cases j with
  | zero =>
    simp [conv,value,verticalSeq,delay,initial,sub_eq_neg_add,← sq,hw.base _ hx s]
  | succ j =>
    have he := congrFun (hw.step j _ hx) s
    have hc : cross W j x s = cross (value W x s) j := by
      simp [cross,value,Finset.sum_apply]
    simp only [Pi.sub_apply,Pi.add_apply,conv_succ,delay,Nat.succ_ne_zero,
      ite_false,Nat.add_sub_cancel,initial,zero_add,verticalSeq,value,middleSeq,horizontalSeq,rd]
    simp only [source,act,A,Pi.sub_apply,Pi.add_apply,hc] at he
    by_cases hj : j = 0
    · simp only [ite_eq_left hj,coeff] at he ⊢
      linarith only [he]
    simp only [ite_eq_right hj] at he ⊢
    linarith only [he]

def innerSum (ρ : Field N) (W : Coeff N) (l : ℕ) (h : ℝ) (x : E N) :=
  trunc l h (value W x (ρ x / h))

def inside (d : Data N) (ρ : Field N) (W : Coeff N) (l : ℕ) (h : ℝ) (x : E N) :=
  d.p x + h * innerSum ρ W l h x

lemma sum_smooth (hr : Smooth O ρ) (hw : ∀ i, Reg O (W i)) (l : ℕ) (h : ℝ) :
    Smooth O (innerSum ρ W l h) := fun _ hx => ContDiffAt.sum (s := Finset.range (l+1)) fun i _ =>
  (contDiffAt_const (c := h^i)).mul (sample_smooth hr (hw i) h _ hx)

lemma sum_lap (ho : IsOpen O) (hr : Smooth O ρ) (hw : ∀ i, Reg O (W i)) (hx : x ∈ O)
    (l : ℕ) (h : ℝ) :
    Lap (innerSum ρ W l h) x =
      trunc l h (horizontalSeq W x (ρ x/h)) +
      h⁻¹ * trunc l h (middleSeq ρ W x (ρ x/h)) +
      ((h⁻¹)^2 * speedSq ρ x) * trunc l h (verticalSeq W x (ρ x/h)) := by
  have he := lap_series (Finset.range (l+1)) (fun i => h^i) (fun i => sample ρ h (W i))
    (x := x) fun i _ => sample_smooth hr (hw i) h _ hx
  refine he.trans ?_
  rw [← trunc_scale,← trunc_scale,← trunc_add,← trunc_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (h^i * ·) (sample_lap ho hr (hw i) hx h)


lemma smooth_inside (hp : Smooth O d.p) (hr : Smooth O ρ) (hw : ∀ i, Reg O (W i))
    (l : ℕ) (h : ℝ) : Smooth O (inside d ρ W l h) :=
  fun x hx => (hp x hx).add (contDiffAt_const.mul (sum_smooth hr hw l h _ hx))

lemma lap_inside (hp : Smooth O d.p) (hr : Smooth O ρ) (hw : ∀ i, Reg O (W i)) (hx : x ∈ O)
    (l : ℕ) (h : ℝ) :
    Lap (inside d ρ W l h) x = Lap d.p x + h * Lap (innerSum ρ W l h) x := by
  have hs := (sum_smooth hr hw l h x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  exact (((hp x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add
    (contDiffAt_const.mul hs)).trans (congrArg (Lap d.p x + ·)
      (InnerProductSpace.laplacian_smul h hs))

def leftover (d : Data N) (ρ : Field N) (W : Coeff N) (l : ℕ) (h : ℝ) (x : E N) :=
  let s := ρ x/h
  top l h (value W x s) - (middleSeq ρ W x s + initial (Lap d.p x)) l -
    delay (horizontalSeq W x s) l - h * horizontalSeq W x s l

lemma Inner.residual (hw : Inner v d O S ρ p q W) (ho : IsOpen O) (hr : Smooth O ρ)
    (hp : Smooth O d.p) (hx : x ∈ O) (hu : speedSq ρ x = 1)
    (he : d.q x = q x * ρ x) (hh : 0 < h) (l : ℕ) :
    Corner.residual d (inside d ρ W l) h x = h^(l+1) * leftover d ρ W l h x := by
  have hs := fun i => (hw.bound i).reg
  refine Eq.trans ?_ (residual_identity (hw.ident hx (ρ x/h)) l h)
  rw [Corner.residual,F,lap_inside hp hr hs hx,sum_lap ho hr hs hx,hu,mul_one,he,
    trunc_add,trunc_initial,inside,add_sub_cancel_left,innerSum]
  field_simp
  ring

end Corner.RefBuild
