module
public import Resonant.GrowthJets.Solution

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

variable (M : LowMode R v S U a δ B D F α Y)
include M

lemma represented : ∀ᶠ i in R.l, Smooth (B i).d.closed (regularize B Y i) ∧
    Same (B i).d (Y i) (regularize B Y i) ∧ Neumann (B i).d (regularize B Y i) := by
  filter_upwards [M.reg,M.event] with i hi hm
  obtain ⟨hr,he⟩ := rep hi
  exact ⟨hr,he,neumann_same (B i).ok hm.2.1 hr he⟩

lemma mode_equation : ∀ᶠ i in R.l, ∀ x ∈ (B i).d.Ω,
    Lap (regularize B Y i) x = ((R.h i)^2)⁻¹ *
      ((price R B F i x - α i)*regularize B Y i x) := by
  filter_upwards [represented M,price_eq M.trial,M.event,M.trial.regular,R.pos]
    with i hi he hm hr hp x hx
  have hh : Y i =ᶠ[𝓝 x] regularize B Y i :=
    ((B i).ok.isOpen.eventually_mem hx).mono fun _ hz => hi.2.1 (subset_closure hz)
  rw [← UC.lap_congr hh,← hh.eq_of_nhds,he _ (subset_closure hx),Travel.potential,
    ← mode_eq (B i).ok hp hr.1 hm.2 (subset_closure hx),inv_mul_cancel_left₀ (by positivity)]

lemma mode_tower (k : ℕ) : Tower R false B (regularize B Y) k := by
  induction k with
  | zero =>
    refine of_value ((represented M).mono fun _ hi => hi.1) (M.cost.congr (over_iff.mpr ?_))
    filter_upwards [represented M] with i hi x hx
    exact (hi.2.1 hx).symm
  | succ k ih =>
    have hΔ := (((price_tower M.trial k).sub (Tower.scalar B M.value k)).mul ih).smul
      (inv_power R 2)
    refine ih.gain (hΔ.same (ih.reg.mono fun _ hi _ hx => Zoom.lap_inf (hi _ hx)) ?_)
      M.trial.setup.data M.trial.mem ((represented M).mono fun _ hi => hi.2.2)
    filter_upwards [mode_equation M] with i hi x hx
    rw [lap,hi x hx]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,Real.rpow_two]

end Corner.GrowthJets
