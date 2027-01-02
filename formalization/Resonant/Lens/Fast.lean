module
public import Resonant.Lens.Normalize

@[expose] public noncomputable section
namespace Corner.Lens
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
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


variable {F : Slow N ℝ}

lemma Resolves.fast_tame (h : Resolves b L A F) (hL : 0 ≤ L)
    (hs : Seen (fun i => (b i).spot) F)
    (he : ∀ (c : Sample.Path N) t, F (c.run t) = F c.base) :
    Tame (fun _ : ι => (0:Box N)) (fun i z =>
      (b i).view L (fast F A) z / (1+|(b i).view L (fast F A) 0|)) := by
  have ht := at_zero (ι := ι) (G := fun z : Box N => Real.exp (-(z.1*A)))
    ((contDiff_fst.mul contDiff_const).neg.exp)
  refine ((h.normal hL hs he).mul ht).congr fun i => .of_forall fun z => ?_
  let p := b i
  rw [Probe.view_zero]
  change ((p.view L (fixedField F) z / (p.h*Real.exp z.1)^A) /
    (1+|F p.a p.x / p.h^A|)) = (p.view L (fixedField F) z / width F A p) * Real.exp (-(z.1*A))
  rw [Real.mul_rpow p.pos.le (Real.exp_pos _).le,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,abs_div,abs_of_pos (p.pow _),Real.exp_neg]
  unfold width
  have hp := p.pow A
  field_simp

def pickup (W : Profile N) (F : Slow N ℝ) (A : ℝ) : Piece N :=
  fun a _ h x => W a x (F a x / h^A)

lemma waves_cost {W : Profile N} (hw : Waves M W) (hb : ∀ i, OuterPath.Far M (b i).spot)
    (hr : Resolves b L A F) (hL : 0 ≤ L) (hs : Seen (fun i => (b i).spot) F)
    (he : ∀ (c : Sample.Path N) t, F (c.run t) = F c.base)
    (hp : ∀ i, 0 ≤ F (b i).a (b i).x) : Cost b L 0 (pickup W F A) := by
  induction hw with
  | @wave G V hg hv =>
    have ht := (Cost.slow (b := b) (hg.bound hb) hL).tame
    have hm := mode_sample (A := fun i => (b i).view L (fast F A)) (a := fun _ => 0) hv
      (fun i => by rw [Probe.view_zero]; exact div_nonneg (hp i) ((b i).pow _).le)
      (hr.fast_tame hL hs he)
    exact Cost.plain (ht.mul hm)
  | add _ _ ih ij => exact ih.add ij
  | congr _ ht ih =>
    refine ih.congr fun i => ?_
    have h₀ := ht (b i).c (b i).spot.member (b i).spot.point (M.off _ (hb i))
    filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (b i).loc).eventually h₀]
      with z hz
    exact congrFun hz.symm _

end Corner.Lens
