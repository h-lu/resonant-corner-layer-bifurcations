module
public import Resonant.OuterPath.Germs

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

lemma fixed (hp : Stable M A) : Waves M (fun a => coeff (A a)) := by
  convert Waves.wave hp Modes.one using 1
  ext
  simp [coeff,waveOf,RefBuild.wave]

lemma zero (M : Setup N) : Waves M 0 := fixed (Stable.const M (0:ℝ))

lemma wave_mul (h : Waves M W) (hp : Stable M A) (hv : Modes V) :
    Waves M (waveOf A V * W) := by
  induction h with
  | @wave q B hq hu =>
    rw [show waveOf A V * waveOf q B =
        waveOf (A*q) (V*B) by ext; simp [waveOf,RefBuild.wave]; ring]
    exact Waves.wave (hp.mul hq) (hv.mul hu)
  | add _ _ hi hj => rw [mul_add]; exact hi.add hj
  | congr _ he hi => exact hi.congr ((EqualNear.refl M _).mul he)

lemma mul (hu : Waves M W) (hv : Waves M H) : Waves M (W*H) := by
  induction hu with
  | wave hp hf => exact hv.wave_mul hp hf
  | add _ _ hi hj => rw [add_mul]; exact hi.add hj
  | congr _ he hi => exact hi.congr (he.mul (EqualNear.refl M _))

lemma sub (hu : Waves M W) (hv : Waves M H) : Waves M (W-H) := by
  rw [sub_eq_add_neg,← neg_one_mul]
  exact hu.add ((fixed (Stable.const M (-1:ℝ))).mul hv)

lemma sum {I : Finset ι} {F : ι → Profile N}
    (hf : ∀ i ∈ I, Waves M (F i)) : Waves M (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma total {I : Finset ι} {F : ι → Profile N}
    (hf : ∀ i ∈ I, Waves M (F i)) : Waves M (fun a => ∑ i ∈ I, F i a) := by
  simpa only [show (fun a => ∑ i ∈ I, F i a) = ∑ i ∈ I, F i by
    funext a; rw [Finset.sum_apply]] using sum hf

lemma dir (h : Waves M W) (e : E N) : Waves M (fun a => pd (W a) e) := by
  induction h with
  | @wave p V hp hv =>
    apply (Waves.wave (hp.dir e) hv).congr
    intro c hc z hz
    filter_upwards [((hp.joint c hc z hz).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with y hy
    ext t
    have hs : DifferentiableAt ℝ (p (c.run y.1)) y.2 :=
      (hy.differentiableAt (by simp)).comp (f := fun x => (y.1,x)) y.2
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have ha := (hs.hasFDerivAt.mul_const (V t)).fderiv
    exact (mul_comm _ _).trans (DFunLike.congr_fun ha e).symm
  | @add U V hu hv hi hj =>
    apply (hi.add hj).congr
    intro c hc z hz
    filter_upwards [hu.near_reg (c := c) (z := z) hc hz 1,
      hv.near_reg (c := c) (z := z) hc hz 1] with y hy hw
    ext t
    have h1 := ((hy t).comp (f := fun x => ((y.1,x),t)) y.2
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by simp)
    have h2 := ((hw t).comp (f := fun x => ((y.1,x),t)) y.2
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by simp)
    exact (DFunLike.congr_fun (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv e).symm
  | congr _ he hi => exact hi.congr (he.dir e)

end Waves


end Corner.OuterPath
