module
public import Resonant.ModeGap.Path

@[expose] public noncomputable section
namespace Corner.ModeGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}

structure Setting (v : Normal) (S : Scale) (M : Cylinder) (L : Levels)
    (ψ : Traveling) : Prop extends Estimates v S M where
  torus : M.toroidal = true
  waves : Waves v M L ψ
  split : SeparateDegrees v M

def Along (R : Regime ι) (L : Levels) (N m₀ : ι → ℕ) :=
  ∀ᶠ i in R.l, CenterAt L (R.h i) (N i) (m₀ i)

lemma energy_limit (D : Setting v S M L ψ) (h : Along R L N m₀) :
    Tendsto (fun i => meridianK M (R.h i) (N i)^2 + (R.h i*m₀ i)^2) R.l (𝓝 v.a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,R.down.eventually (Quartic.mean_energy D.cal.a_pos D.smooth D.waves hε)]
    with i hi hj
  rw [Real.dist_eq,← Centers.energy_eq]
  exact hj _ _ (Or.inl D.torus) hi.1 hi.2.2

lemma window (D : Setting v S M L ψ) (h : Along R L N m₀) (hc : 0 < c) :
    SlowDemod.Window R v M L c N m₀ := by
  filter_upwards [h,R.down.eventually (Quartic.mean_near D.cal D.smooth D.torus D.waves hc)]
    with i hi hj
  exact ⟨hj _ _ hi.1 hi.2.2,hi.1⟩

lemma gaps (D : Setting v S M L ψ) (h : Along R L N m₀) :
    Gaps R v M 0 ∧ Gaps R v M (doubled m₀) := by
  have he := R.down.eventually (Quartic.gaps D.cal D.smooth D.torus D.waves D.split)
  constructor
  · filter_upwards [h,he] with i hi hj
    exact (hj _ _ hi).2 _ hi.2.1.ne
  filter_upwards [h,he] with i hi hj
  exact (hj _ _ hi).2 _ (by have := hi.2.1; unfold doubled; omega)

lemma high (D : Setting v S M L ψ) (h : Along R L N m₀) : Large R N := by
  have ha := D.cal.a_pos
  have hp := D.smooth.1
  refine large (h.mono fun _ hi => hi.1)
    (show 0 < (v.a+2)/M.ρ by positivity) ?_
  filter_upwards [(energy_limit D h).eventually (Iic_mem_nhds (lt_add_one _))]
    with i hi
  rw [le_div_iff₀ hp,mul_right_comm]
  change meridianK M (R.h i) (N i)^2 + (R.h i*m₀ i)^2 ≤ v.a+1 at hi
  change meridianK M (R.h i) (N i) ≤ _
  nlinarith only [hi,sq_nonneg (R.h i*m₀ i),sq_nonneg (meridianK M (R.h i) (N i)-1/2)]

lemma track (D : Setting v S M L ψ) (h : Along R L N m₀)
    (hu : ∃ U : Ultrafilter ι, R.l = U) : ∃ s, Track R v M N m₀ s := by
  let F := fun i => meridianK M (R.h i) (N i)^2
  obtain ⟨U,hU⟩ := hu
  have : R.l.NeBot := hU.symm ▸ (inferInstance : NeBot (U : Filter ι))
  have ha := D.cal.a_pos
  have he := energy_limit D h
  have hb : ∀ᶠ i in U, F i ∈ Icc (0:ℝ) (v.a+1) := by
    rw [← hU]
    filter_upwards [he.eventually (Iic_mem_nhds (lt_add_one _))] with i hi
    exact ⟨sq_nonneg _,(le_add_of_nonneg_right (sq_nonneg _)).trans hi⟩
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map F) (le_principal_iff.mpr hb)
  have hf : Tendsto F R.l (𝓝 x) := by rw [hU]; exact ht
  have hx₁ : x ≤ v.a := le_of_tendsto_of_tendsto hf he
    (Eventually.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _))
  have hs : v.a*(x/v.a) = x := mul_div_cancel₀ x ha.ne'
  refine ⟨x/v.a,⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx₁⟩,by rw [hs]; exact hf,
    ?_,high D h,(gaps D h).1,(gaps D h).2⟩
  rw [mul_sub,mul_one,hs]
  exact (he.sub hf).congr fun i => add_sub_cancel_left _ _

lemma all_centers (D : Setting v S M L ψ) {Q : ℝ → ℕ → ℕ → Prop}
    (hp : ∀ (R : Regime ℕ) [R.l.NeBot] (N m₀ : ℕ → ℕ) (s : ℝ),
      Along R L N m₀ → Track R v M N m₀ s → ∀ᶠ i in R.l, Q (R.h i) (N i) (m₀ i)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m → Q h n m := by
  by_contra! hn
  obtain ⟨a,ha,he⟩ := exists_seq_forall_of_frequently hn
  choose N m₀ hc hb using he
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let R : Regime ℕ := ⟨F,a,ha.mono_left (Ultrafilter.of_le _)⟩
  have ht : Along R L N m₀ := Eventually.of_forall hc
  obtain ⟨s,hs⟩ := track D ht ⟨F,rfl⟩
  have : R.l.NeBot := inferInstanceAs (NeBot (F : Filter ℕ))
  obtain ⟨i,hi⟩ := (hp R N m₀ s ht hs).exists
  exact hb i hi

end Corner.ModeGap
