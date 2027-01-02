module
public import Resonant.SupWave.Split

@[expose] public noncomputable section
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open Orbit
variable {q : Point v M S L ψ c C}


lemma Majorant.triangle (hk : Majorant K) (hf : rapidWave f) (hg : rapidWave g) :
    K (f+g) ≤ K f + K g := by
  have ht := hk.sub hf (smul_rapid hg (-1))
  rwa [hk.mul hg,norm_neg,norm_one,one_mul,neg_one_smul,sub_neg_eq_add] at ht

lemma tail (hv : Calibrated v) (hm : ModelSmooth M)
    (H : WaveGram.Approximation v M S L ψ c C A) (hk : Majorant K) (hn : j ≤ n) :
    ∃ B > 0, ∀ q : Point v M S L ψ c C, K (trunc A n q - trunc A j q) ≤ B*q.h^j := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨1,one_pos,fun q => ?_⟩
    have hz := hk.mul zero_rapid 0
    rw [zero_smul,norm_zero,zero_mul] at hz
    rw [sub_self,hz,one_mul]
    exact pow_nonneg q.band.valid.hp.le _
  | succ n hn ih =>
    obtain ⟨B,hB,he⟩ := ih
    obtain ⟨D,hD,hf⟩ := hk.uniform (coefficients hv hm H.beta (H.amplitude n) S L ψ c C)
    refine ⟨B+D,add_pos hB hD,fun q => ?_⟩
    rw [trunc_more,add_sub_right_comm,add_mul]
    have hu := coefficient_rapid H.beta (H.amplitude n) q.momentum
    refine (hk.triangle (sub_rapid (trunc_rapid H n q) (trunc_rapid H j q))
      (smul_rapid hu _)).trans (add_le_add (he q) ?_)
    rw [hk.mul hu,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.band.valid.hp.le,mul_comm]
    exact mul_le_mul (hf q) (pow_le_pow_of_le_one q.band.valid.hp.le q.band.size hn)
      (pow_nonneg q.band.valid.hp.le _) hD.le

lemma below (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A)
    (hk : Majorant K) (j : ℕ) :
    ∃ B > 0, ∀ᶠ q in (regime v M S L ψ c C).l,
      K (actual q - trunc A j q) ≤ B*q.h^j := by
  have he := hk.small (R := orders (regime v M S L ψ c C)) (F := WaveBounds.residual A) (weighted_L2 hv hd hD hm H)
  have hu := eventually_orders.mp (he j)
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop j).and hu).exists
  obtain ⟨B,hB,hf⟩ := tail hv hm.1 H hk (show j ≤ n+2 by omega)
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [ht] with q hq
  have h₀ : K (actual q - trunc A (n+2) q) ≤ q.h ^ j := by
    change ‖K (actual q - trunc A (n+2) q)‖ ≤ q.h ^ (j:ℝ) at hq
    rwa [Real.norm_of_nonneg (hk.nonneg _),Real.rpow_natCast] at hq
  have ha := (actual_tame hv hd hD hm H.ready).rapid q
  have h₁ := trunc_rapid H (n+2) q
  have h₂ := trunc_rapid H j q
  rw [add_mul,one_mul,← sub_add_sub_cancel (actual q) (trunc A (n+2) q) (trunc A j q)]
  exact (hk.triangle (sub_rapid ha h₁) (sub_rapid h₁ h₂)).trans (add_le_add h₀ (hf q))


end Corner.SupWave
