module
public import Resonant.Shell.Carry

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

lemma sub_down (hh : Down H) (hj : StrictMono J) : Down (H ∘ J) :=
  ⟨fun _ => hh.1 _,hh.2.1.comp_monotone hj.monotone,hh.2.2.comp hj.tendsto_atTop⟩

lemma sub_isolated (hi : Isolated d U H L A 2) (hj : StrictMono J) :
    Isolated d U (H ∘ J) L A 2 := by
  obtain ⟨hh,hl,ha,f,hf,hg⟩ := hi
  refine ⟨sub_down hh hj,hl,ha,f ∘ J,?_,hj.tendsto_atTop.eventually hg⟩
  intro K hk
  obtain ⟨C,hc,he⟩ := hf K hk
  exact ⟨C,hc,hj.tendsto_atTop.eventually he⟩

lemma angular_bounds (hN : 2 ≤ N) (hl : N ≤ l) :
    (l:ℝ) ≤ Real.sqrt (AngularEnergy N l) ∧ Real.sqrt (AngularEnergy N l) ≤ 2*l := by
  have hm : (1:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N-1 by omega)
  have hn : ((N-1:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast (show N-1 ≤ l by omega)
  have hp : 0 ≤ (l:ℝ) := by positivity
  constructor
  · apply Real.le_sqrt_of_sq_le
    unfold AngularEnergy
    nlinarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  unfold AngularEnergy
  nlinarith

lemma comparable (hN : 2 ≤ N) (ha : 0 < a) (c : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ h : ℝ, |h - a / Real.sqrt (AngularEnergy N l)| ≤ c/(l:ℝ)^3 →
      a/4 ≤ h*l ∧ h*l ≤ 2*a := by
  filter_upwards [eventually_ge_atTop N,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4*c/a))] with l hl hc h he
  have hp : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hpos : 0 < (l:ℝ) := by linarith
  obtain ⟨hs,hs'⟩ := angular_bounds hN hl
  have ht := hpos.trans_le hs
  have h₁ : a/2 ≤ a / Real.sqrt (AngularEnergy N l) * l := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    nlinarith
  have h₂ : a / Real.sqrt (AngularEnergy N l) * l ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left hs ha.le
  have h₃ : c / (l:ℝ)^3 * l ≤ a/4 := by
    have hc' := (div_le_iff₀ ha).mp hc
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hb : 4*c ≤ a*l^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (l:ℝ) ≤ (l:ℝ)^2 by nlinarith) ha.le]
    nlinarith [mul_le_mul_of_nonneg_right hb hpos.le]
  have hd := (mul_le_mul_of_nonneg_right he hpos.le).trans h₃
  have hx : |(h - a / Real.sqrt (AngularEnergy N l))*l| ≤ a/4 := by
    rw [abs_mul,abs_of_pos hpos]
    exact hd
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

end Corner.Shell
