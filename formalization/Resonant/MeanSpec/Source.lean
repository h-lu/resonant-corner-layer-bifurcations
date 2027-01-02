module
public import Resonant.MeanSpec.Potential

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Trial R v B S D Λ a δ P F)
include H

def source (d : Data N) (D : Set (E N)) (Λ : Refs N) (h : ℝ) (p u : Field N) : Field N :=
  if u = baseR d D Λ p h then errorR d D Λ p h else 0

def forcing (R : Regime ι) (B : Base N) (D : Set (E N)) (Λ : Refs N) (P F : ι → Field N)
    (i : ι) : X B :=
  Away.trace B (source B.d D Λ (R.h i) (P i) (F i)) + R.h i •
    (Away.trace B (Lap (P i)) - Away.trace B (Lap B.d.p))

lemma Trial.source_reg :
    ∀ᶠ i in R.l, Smooth B.d.closed (source B.d D Λ (R.h i) (P i) (F i)) := by
  filter_upwards [H.picks,R.down.eventually H.setup.res_smooth] with i hp hi
  unfold source
  split
  · exact hi _ hp
  exact fun _ _ => contDiffAt_const

lemma Trial.source_jets (n : ℕ) :
    Away.Jets R false n (fun i => Away.trace B (source B.d D Λ (R.h i) (P i) (F i))) := by
  refine Away.Jets.of_spatial H.source_reg (H.source_reg.mono fun i hi => trace_eq B hi) ?_ n
  intro j
  refine ⟨fun _ => 1,Rate.const R zero_le_one,?_⟩
  filter_upwards [H.picks,R.down.eventually (H.setup.res_bound j 0)] with i hp hi x hx
  unfold source
  split
  · simpa only [Real.rpow_zero] using hi _ hp x hx
  simp

lemma Trial.mean_lap :
    ∀ᶠ i in R.l, Smooth B.d.closed (Lap (P i)) :=
  H.picks.mono fun _ hp _ hx => Zoom.lap_inf (H.setup.pool.1 _ hp _ hx)

lemma Trial.lap_jets (n : ℕ) :
    Away.Jets R false n (fun i => Away.trace B (Lap (P i))) := by
  refine Away.Jets.of_spatial H.mean_lap (H.mean_lap.mono fun i hi => trace_eq B hi) ?_ n
  intro j
  obtain ⟨C,hC,hb⟩ := MeanZoom.jets H.setup.pool (j+2)
  refine ⟨fun _ => Annulus.cost N*C,Rate.const R (mul_nonneg ?_ hC.le),?_⟩
  · unfold Annulus.cost; positivity
  filter_upwards [H.picks] with i hp x hx
  exact (local_lap (H.setup.pool.1 _ hp x hx) j).trans
    (mul_le_mul_of_nonneg_left (hb _ hp _ hx) (by unfold Annulus.cost; positivity))



lemma Trial.force_jets (n : ℕ) : Away.Jets R false n (forcing R B D Λ P F) := by
  have hd : Smooth B.d.closed (Lap B.d.p) := fun _ hx => Zoom.lap_inf (B.ok.mean_smooth _ hx)
  have hh : Away.Jets R false n (fun _ => Away.trace B (Lap B.d.p)) := by
    simp only [Away.trace,dite_eq_left hd]
    exact Away.Jets.smooth R n hd
  exact (H.source_jets n).add (((H.lap_jets n).sub hh).smul (Cost.h R))

lemma Trial.force_read : ∀ᶠ i in R.l, Realizes B
    (residual B.d (adjustedField B P F i) (R.h i)) (forcing R B D Λ P F i) := by
  have hd : Smooth B.d.closed (Lap B.d.p) := fun _ hx => Zoom.lap_inf (B.ok.mean_smooth _ hx)
  filter_upwards [H.source_reg,H.mean_lap,H.picks,H.chosen,H.original,R.pos]
    with i hs hl hp hc ho hh x
  have he : residual (B.d.mean (P i)) (fun _ => F i) (R.h i) x =
      source B.d D Λ (R.h i) (P i) (F i) x := by
    unfold source
    split
    · rename_i he
      rw [he]
      rfl
    rename_i hn
    have hsol := (hc.resolve_left hn).1
    rw [residual,Zoom.solves_closed (H.setup.geom hp) hsol x.2,zero_div]
    rfl
  unfold adjustedField forcing
  rw [shift_res B.ok (H.setup.pool.1 _ hp) ho.1 x.2 hh,he,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,← trace_eq B hs x,← trace_eq B hl x,
    ← trace_eq B hd x]
  rfl


end Corner.MeanSpec
