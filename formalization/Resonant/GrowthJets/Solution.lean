module
public import Resonant.GrowthJets.Data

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

abbrev base (R : Regime ι) (B : ι → Base N) (F : ι → Family N) :=
  regularize B (solution R F)

abbrev price (R : Regime ι) (B : ι → Base N) (F : ι → Family N) :=
  fun i => (2/R.h i) • (base R B F i - mean B i)

variable (H : Trial R v S U a δ B D F)
include H

lemma chosen : ∀ᶠ i in R.l, Smooth (B i).d.closed (base R B F i) ∧
    Same (B i).d (solution R F i) (base R B F i) ∧ Neumann (B i).d (base R B F i) := by
  filter_upwards [H.regular] with i hi
  obtain ⟨hr,he⟩ := rep hi.2
  exact ⟨hr,he,neumann_same (B i).ok hi.1 hr he⟩

lemma price_eq : ∀ᶠ i in R.l, ∀ x ∈ (B i).d.closed,
    price R B F i x = potential R B F i x := by
  filter_upwards [chosen H] with i hi x hx
  simp only [price,mean,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← hi.2.1 hx,solution,Travel.potential,Z]
  ring

lemma base_cost : Bound R false (closed B) (base R B F) := by
  have hm := (fixed_data H.setup.data H.mem 0).1.value
  have hf := (H.cost.mul_left (Cost.h _)).mul (Cost.const _ ((2:ℝ)⁻¹))
  refine (hm.add hf).congr (over_iff.mpr ?_)
  filter_upwards [chosen H,R.pos] with i hi hp x hx
  change base R B F i x = (B i).d.p x + R.h i * Z (B i).d (F i) (R.h i) x * 2⁻¹
  rw [← hi.2.1 hx,solution,Z]
  field_simp
  ring

lemma equation : ∀ᶠ i in R.l, ∀ x ∈ (B i).d.Ω,
    Lap (base R B F i) x = ((R.h i)^3)⁻¹ *
      (((base R B F i x - (B i).d.p x)^2 - ((B i).d.q x)^2) -
        R.h i^2 * remainder R U B D F i x) := by
  filter_upwards [chosen H,H.chosen,R.pos] with i hi he hp x hx
  have hm : solution R F i =ᶠ[𝓝 x] base R B F i :=
    ((B i).ok.isOpen.eventually_mem hx).mono fun _ hz => hi.2.1 (subset_closure hz)
  have h₀ : remainder R U B D F i x = Corner.F (B i).d (R.h i) (base R B F i) x / R.h i^2 := by
    rw [Corner.F,← UC.lap_congr hm,← hm.eq_of_nhds]
    unfold remainder
    split
    · rename_i h
      rw [h]
      rfl
    rename_i h
    have hs := (he.resolve_left h).1.2.2 _ hx
    rw [Corner.F] at hs
    rw [solution,hs,zero_div,Pi.zero_apply]
  rw [h₀,Corner.F]
  field_simp
  ring

lemma base_tower (k : ℕ) : Tower R false B (base R B F) k := by
  induction k with
  | zero => exact of_value ((chosen H).mono fun _ hi => hi.1) (base_cost H)
  | succ k ih =>
    obtain ⟨hm,hq⟩ := fixed_data H.setup.data H.mem k
    have hΔ := (((ih.sub hm).square.sub hq.square).sub
      ((residual_bound H k).smul (Cost.pow R 2))).smul (inv_power R 3)
    refine ih.gain (hΔ.same (ih.reg.mono fun _ hi _ hx => Zoom.lap_inf (hi _ hx)) ?_)
      H.setup.data H.mem ((chosen H).mono fun _ hi => hi.2.2)
    filter_upwards [equation H] with i hi x hx
    rw [lap,hi x hx]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,mean,gap,sq,
      show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

lemma price_tower (k : ℕ) : Tower R false B (price R B F) k := by
  refine ((base_tower H k).sub (fixed_data H.setup.data H.mem k).1).smul ?_
  exact ((Cost.const R (2:ℝ)).mul (inv_power R 1)).congr
    (Eventually.of_forall fun _ => by simp [div_eq_mul_inv])

end Corner.GrowthJets
