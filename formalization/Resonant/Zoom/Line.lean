module
public import Resonant.Zoom.Translate

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}
variable {p q : ProjX N} {pᵢ : ι → ProjX N}
variable {z : ι → E N} {w : ι → Fin n → E N} {t : Fin n → E N}



lemma diagonal (he : ‖e‖ = 1) (a v : E N) (f : Field N) (n) (x : E N) :
    ten (fun w => proj e w.2) (fun y => f (a+y)) n (x,fun _ => v) =
      dir (proj e v) f n (a+x) := by
  induction n generalizing x v with
  | zero => rfl
  | succ n ih =>
    have hh : proj e (proj e v) = proj e v := proj_eq_self (height_proj he v)
    simp only [ten,ih,hh,dir,D,fderiv_comp_add_left]

def FlatAlong (e : E N) (f : Field N) :=
  ∀ j : Fin N, ∀ x, D f (proj e (standard j)) x = 0

def trace (e : E N) (f : Field N) (s : ℝ) := f (s • e)

lemma FlatAlong.project (h : FlatAlong e f) (x v : E N) : D f (proj e v) x = 0 := by
  have ht := congrArg (fun z => fderiv ℝ f x (proj e z)) (vector_sum v)
  unfold FlatAlong at h
  simp only [map_sum,map_smul,← show ∀ j : Fin N, D f (proj e (standard j)) x =
    fderiv ℝ f x (proj e (standard j)) from fun _ => rfl,h,smul_zero,Finset.sum_const_zero] at ht
  exact ht.symm

lemma FlatAlong.rep (h : FlatAlong e f) (hf : ContDiff ℝ ∞ f) (x : E N) :
    f x = trace e f (height e x) := by
  have ht := along_zero hf (fun y => h.project y x) (height e x • e) 1
  rwa [one_smul,add_comm,proj_add] at ht

lemma trace_smooth (hf : ContDiff ℝ ∞ f) (e : E N) : ContDiff ℝ ∞ (trace e f) :=
  hf.comp (contDiff_id.smul contDiff_const)

lemma line_D {V : ℝ → ℝ} (hV : Differentiable ℝ V) (v : E N) :
    D (fun y => V (height e y)) v = fun y => height e v * deriv V (height e y) := by
  funext y
  have he := (hV (height e y)).hasDerivAt.comp_hasFDerivAt y (height e).hasFDerivAt
  rw [mul_comm]
  exact congrArg (fun L : E N →L[ℝ] ℝ => L v) he.fderiv

lemma line_lap {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) (he : ‖e‖ = 1) (x : E N) :
    Lap (fun y => V (height e y)) x = iteratedDeriv 2 V (height e x) := by
  have h : ContDiffAt ℝ 2 (fun y => V (height e y)) x :=
    (hV.comp (height e).contDiff).contDiffAt
  have hd := (show ContDiff ℝ (1+1) V from hV).deriv'.differentiable (by decide)
  have ha : ∑ j : Fin N, (height e (standard j))^2 = 1 := by
    simpa [height,standard,EuclideanSpace.inner_single_right,he] using
      (EuclideanSpace.real_norm_sq_eq e).symm
  rw [lap_d h]
  refine Eq.trans ?_ (show (∑ j : Fin N, (height e (standard j))^2) *
    iteratedDeriv 2 V (height e x) = _ by rw [ha,one_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [line_D (hV.differentiable (by decide)),D,fd_mul,smul_apply,smul_eq_mul,
    ← show D (fun y => deriv V (height e y)) (standard i) x =
      fderiv ℝ (fun y => deriv V (height e y)) x (standard i) from rfl,line_D hd]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_two,mul_assoc]

lemma FlatAlong.lap (h : FlatAlong e f) (he : ‖e‖ = 1) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Lap f (s • e) = iteratedDeriv 2 (trace e f) s := by
  have hh := line_lap ((trace_smooth hf e).of_le (by simp)) he (s • e)
  rw [← show f = _ from funext (h.rep hf),map_smul,height_one he,smul_eq_mul,mul_one] at hh
  exact hh

end Corner.Zoom

