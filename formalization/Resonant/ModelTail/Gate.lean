module
public import Resonant.ModelTail.Tail

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds
variable {H₀ : Wave → ℝ} {Z₁ : ι → Wave}


def gate (M : Cylinder) (h c : ℝ) (p : Plane) : ℝ := M.cutoff (c*p.1/Rlog h)
def trim (M : Cylinder) (h c : ℝ) (f : Wave) := asWave (gate M h c) * f

lemma gate_full (hm : ModelSmooth M) (hh : 0 < Rlog h) (hc : 0 < c)
    (hp : |p.1| ≤ c⁻¹ * Rlog h) : gate M h c p = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hm
  apply (he _).2.2
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul,abs_mul,abs_of_pos hc]
  exact (le_inv_mul_iff₀ hc).mp hp

lemma gate_off (hd : Valid M h) (hz : 2 * Rlog h ≤ c * |p.1|) (hc : 0 ≤ c) :
    gate M h c p = 0 := by
  apply hd.off
  rwa [abs_mul,abs_of_nonneg hc]

lemma gate_slab (hd : Valid M h) (hc : 1 ≤ c) : Slab h (gate M h c) := by
  refine ⟨hd.cut.2.1.comp ((contDiff_const.mul contDiff_fst).div_const _),
    fun z x => rfl,fun p hp => ?_⟩
  exact gate_off hd ((le_of_not_ge hp).trans (le_mul_of_one_le_left (abs_nonneg _) hc))
    (zero_le_one.trans hc)

open TubeJets in
lemma gate_symbol (hm : ModelSmooth M) (R : Regime ι) (hc : 1 ≤ c) :
    GraphBounds.Symbol R (fun i => gate M (R.h i) c) := by
  refine TubeJets.symbol ?_ ((R.down.eventually (valid hm)).mono fun _ hi => gate_slab hi hc)
  have hh : Cost R false (fun i => (Rlog (R.h i))⁻¹) := by
    apply Cost.of_le (Rate.const R (a := 1) zero_le_one)
    filter_upwards [(Shear.large.comp R.down).eventually (eventually_ge_atTop 1)] with i hi
    have hp : 0 < Rlog (R.h i) := zero_lt_one.trans_le hi
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ hi
  have ht : TubeJets.Controlled R (fun i p => c * p.1 / Rlog (R.h i)) := by
    simp only [div_eq_mul_inv]
    exact ((TubeJets.Controlled.const R c).mul (vertical R)).mul (TubeJets.Controlled.fixed hh)
  intro u hu n
  have hk : ∀ᶠ i in R.l, c * (u i).1 / Rlog (R.h i) ∈ Icc (-(2*c)) (2*c) := by
    filter_upwards [hu,R.down.eventually log_pos] with i hi hp
    apply abs_le.mp
    have he := zero_le_one.trans hc
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left (in_box hi) he).trans_eq (by ring)
  exact JetPull.chain (G := fun _ => M.cutoff)
    (JetPull.compact isCompact_Icc (fun _ _ => (frame hm).cut.2.1.contDiffAt) hk n) (ht hu n)

lemma Local.trimmed (hy : Local R Y) (hm : ModelSmooth M) (hc : 1 ≤ c) :
    Local R (fun i => trim M (R.h i) c (Y i)) := hy.symbol (gate_symbol hm R hc)

lemma Local.removed (hy : Local R Y) (hm : ModelSmooth M) (hc : 1 ≤ c) :
    Negligible R (fun i => Y i - trim M (R.h i) c (Y i)) := by
  have ht := hy.toJets.sub (hy.trimmed hm hc).toJets
  have h₀ := zero_lt_one.trans_le hc
  refine ⟨ht,hy.tail ht.rapid (inv_pos.mpr h₀) ?_ ?_⟩
  · filter_upwards [R.down.eventually log_pos] with i hi z x hz
    simp only [trim,Pi.sub_apply,Pi.mul_apply,asWave,gate_full hm hi h₀ (p := (z,x)) hz,
      Complex.ofReal_one,one_mul,sub_self]
  filter_upwards with i z x
  let a := gate M (R.h i) c (z,x)
  have ha : 0 ≤ a ∧ a ≤ 1 := (frame hm).range _
  change ‖Y i z x - (a:ℂ) * Y i z x‖ ≤ _
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)

end Corner.ModelTail
