module
public import Resonant.GraphBounds.Modes
public import Resonant.JetPull.Summed
public import Resonant.Band.Plane

@[expose] public noncomputable section
namespace Corner.TubeJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {P Q : Strip.Field} {p q : Plane}
  {ι : Type} {R : Regime ι} {u : ι → Plane} {F G : ι → Strip.Field} {I J : Axis}
  {h z x a b : ℝ} {n k : ℕ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U : Family 2}


def OnBox (R : Regime ι) (u : ι → Plane) := ∀ᶠ i in R.l, u i ∈ box (R.h i)
def Controlled (R : Regime ι) (F : ι → Strip.Field) :=
  ∀ ⦃u : ι → Plane⦄, OnBox R u → ∀ n, Path R u false n F

lemma step_slab (hp : Slab h P) (d : Words.Letter) : Slab h (Words.slope d P) := by
  refine ⟨(hp.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hp.per.deriv _,fun p h => ?_⟩
  have he : P =ᶠ[𝓝 p] (fun _ => 0) := (outside h).mono hp.off
  simp [Words.slope,he.fderiv_eq]

lemma shift_slab (hp : Slab h P) (s : List Words.Letter) :
    Slab h (GraphBounds.shift s P) := by
  induction s generalizing P with
  | nil => exact hp
  | cons d s ih => exact ih (step_slab hp d)

lemma zero_mem (h : ℝ) : (0:Plane) ∈ box h := by
  have ht : 0 ≤ 2*Rlog h := mul_nonneg (by norm_num) (sq_nonneg _)
  exact ⟨⟨neg_nonpos.mpr ht,ht⟩,⟨le_rfl,Meridian.positive.le⟩⟩

lemma maximum (hp : Slab h P) : ∃ p ∈ box h, ∀ q, |P q| ≤ |P p| := by
  obtain ⟨p,hp',he⟩ := (compact_box h).exists_isMaxOn ⟨0,zero_mem h⟩
    hp.smooth.continuous.abs.continuousOn
  refine ⟨p,hp',fun q => ?_⟩
  by_cases hq : InBand h q
  · obtain ⟨x,hx,h⟩ := (hp.per q.1).exists_mem_Ico₀ Meridian.positive q.2
    rw [show P q = P (q.1,x) from h]
    exact he (band_mem hq hx)
  rw [hp.off q hq,abs_zero]
  exact abs_nonneg _

lemma Controlled.shift (hf : Controlled R F) (s : List Words.Letter) :
    Controlled R (fun i => GraphBounds.shift s (F i)) := by
  induction s generalizing F with
  | nil => exact hf
  | cons d s ih =>
    refine ih (F := fun i => Words.slope d (F i)) ?_
    exact fun _ hu n => (hf hu (n+1)).next (Cost.const R (Words.dir d))

theorem symbol (hf : Controlled R F) (hs : ∀ᶠ i in R.l, Slab (R.h i) (F i)) :
    GraphBounds.Symbol R F := by
  refine ⟨hs.mono fun _ h => Words.simple h,fun s => ?_⟩
  have h : ∀ i, ∃ p ∈ box (R.h i), Slab (R.h i) (F i) →
      ∀ q, |GraphBounds.shift s (F i) q| ≤ |GraphBounds.shift s (F i) p| := by
    intro i
    by_cases hi : Slab (R.h i) (F i)
    · obtain ⟨p,hp,he⟩ := maximum (shift_slab hi s)
      exact ⟨p,hp,fun _ => he⟩
    exact ⟨0,zero_mem _,fun ht => (hi ht).elim⟩
  choose p hp he using h
  have hu : OnBox R p := Eventually.of_forall hp
  have hh := (hf.shift s hu 0).val
  refine ⟨fun i => ‖GraphBounds.shift s (F i) (p i)‖,hh,?_⟩
  exact hs.mono fun i hi q => (he i hi q).trans_eq (Real.norm_eq_abs _).symm


end Corner.TubeJets
