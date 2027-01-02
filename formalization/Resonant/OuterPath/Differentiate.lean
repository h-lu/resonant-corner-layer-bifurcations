module
public import Resonant.OuterPath.Algebra

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


namespace Waves

lemma weighted (h : Waves M W) (i : ℕ) :
    Waves M (fun a y t => t^i * deriv (W a y) t) := by
  induction h with
  | @wave p V hp hv =>
    convert Waves.wave hp (hv.weighted i) using 1
    ext a x t
    change t^i * deriv (p a x • V) t = _
    rw [deriv_scale _ hv.diff]
    simp only [waveOf,RefBuild.wave,Pi.smul_apply,smul_eq_mul]
    ring
  | @add U V hu hv hi hj =>
    apply (hi.add hj).congr
    intro c hc z hz
    filter_upwards [hu.modes (z := z) (c := c) hc hz,hv.modes (z := z) (c := c) hc hz] with y hy hw
    ext t
    change t^i * deriv (along U c y) t + t^i * deriv (along V c y) t =
      t^i * deriv (along U c y + along V c y) t
    rw [deriv_sum hy.diff hw.diff,Pi.add_apply,mul_add]
  | congr _ he hi =>
    apply hi.congr
    intro c hc z hz
    filter_upwards [he _ hc z hz] with y hy
    exact congrArg (fun v : Line => fun t => t^i * deriv v t) hy

lemma line (h : Waves M W) (j : ℕ) : Waves M (fun a => rd (W a) j) := by
  induction j with
  | zero => simp only [rd_zero]; exact h
  | succ k ih =>
    simp_rw [rd_succ]
    simpa only [pow_zero,one_mul,funext_iff] using ih.weighted 0

lemma tsecond (h : Waves M W) : Waves M (fun a => time (E N) * rd (W a) 2) := by
  have hh := (h.line 1).weighted 1
  simp only [pow_one] at hh
  have he : (fun a => time (E N) * rd (W a) 2) =
      (fun a y t => t * deriv (rd (W a) 1 y) t) := by
    ext a y t
    rw [rd_succ _ 1]
    rfl
  rw [he]
  exact hh

lemma at_line (h : Waves M W) (s : ℝ) : Stable M (fun a x => W a x s) := by
  induction h with
  | wave hp hv => exact hp.mul (Stable.const M _)
  | add _ _ hi hj => exact hi.plus hj
  | congr _ he hi =>
    refine ⟨fun c hc z hz => (hi.joint c hc z hz).congr_of_eventuallyEq ?_,
      fun {ι b} hb => (hi.bound hb).tame.congr fun i => ?_⟩
    · exact (he _ hc z hz).mono fun _ ht => congrFun ht.symm _
    exact (he _ (b i).member (b i).point (M.off _ (hb i))).mono fun _ ht => congrFun ht.symm _

lemma slope (h : Waves M W) : Stable M (fun a x => deriv (W a x) 0) := by
  simpa only [rd,iteratedDeriv_one] using (h.line 1).at_line 0

end Waves


end Corner.OuterPath
