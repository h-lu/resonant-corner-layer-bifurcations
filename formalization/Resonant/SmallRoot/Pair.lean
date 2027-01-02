module
public import Resonant.SmallRoot.Positive

@[expose] public noncomputable section
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

lemma power (hh : 0 < h ∧ h ≤ 1) (hT : 10 ≤ T) :
    h^T ≤ h^9 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith)

lemma narrow (hh : 0 < h ∧ h ≤ 1) (hT : 10 ≤ T) {a} (ha : a ∈ box h T) : |a| ≤ h^8 :=
  ((abs_le.mpr ha).trans (power hh hT)).trans
    (pow_le_pow_of_le_one hh.1.le hh.2 (by decide))

lemma include_both (hw : Waves v M L ψ) (hT : 10 ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, admissible M m → High h n → |L h n m σ| ≤ h^(T+1) →
      ∀ τ, L h n m τ ∈ box h T := by
  obtain ⟨c,hc,_,_,_,_,_,_,_,_,hs,_⟩ := hw.2.2
  obtain ⟨b,hb,hf⟩ := hs (T+1) (by linarith)
  have hk := Azimuth.small.const_mul (b+1)
  rw [mul_zero] at hk
  filter_upwards [eventually_mem_nhdsWithin, Azimuth.small.eventually (Iic_mem_nhds zero_lt_one),
    hf,Azimuth.small_pow (k:=9) (by decide) hc,hk.eventually (Iic_mem_nhds zero_lt_one)]
    with h hp h₁ he hu hi n m σ hm hn ha τ
  change 0 < h at hp
  have hh := (ha.trans (power ⟨hp,h₁⟩ (by linarith : 10 ≤ T+1))).trans hu.le
  have hd := Azimuth.cross_copy (mul_nonneg hb.le (Real.rpow_nonneg hp.le _))
    (he n m ⟨hm,.inr ⟨σ,hh⟩⟩ hn) τ σ
  apply abs_le.mp
  have hy := abs_sub_le (L h n m τ) (L h n m σ) 0
  rw [sub_zero, sub_zero] at hy
  refine hy.trans ((add_le_add hd ha).trans ?_)
  rw [← add_one_mul,Real.rpow_add_one hp.ne',mul_left_comm]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hi

lemma pairs (hv : Calibrated v) (hM : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (hT : 10 ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, admissible M m → High h n → |L h n m σ| ≤ h^(T+1) →
      CenterRank.Selected v M L ψ h n m (box h T) := by
  obtain ⟨c,hc,C,_,ε,hε,p,_,he,_⟩ := hw.2.2
  filter_upwards [include_both hw hT, MeanWindow.degree hs,Strip.valid hM,
    Azimuth.exact_levels hv hM hw.1, Azimuth.small.eventually (gt_mem_nhds zero_lt_one),
    Azimuth.small.eventually (gt_mem_nhds hε),Azimuth.small_pow (k:=8) (by decide) hc,
    Quartic.high_escape 1] with h hb hd ht hx h₁ hε' hδ hu n m σ hm hn ha
  have hp := ht.hp
  have hq := hb _ _ σ hm hn ha
  have hh τ := narrow ⟨hp,h₁.le⟩ hT (hq τ)
  have hy := he _ ⟨hp,hε'⟩
  have hf := (hy.2 n m ⟨hm,.inr ⟨σ,(hh σ).trans hδ.le⟩⟩ hn).1
  obtain ⟨R⟩ := Azimuth.spectrum hv ht
  have hi : ∀ i τ, |L h i m τ| ≤ h^3 → i = n := fun _ _ => MeanWindow.isolated R hy.1 hm
    (hu n hn) (fun τ => (hh τ).trans (pow_le_pow_of_le_one hp.le h₁.le (by decide)))
  refine ⟨⟨⟨hv,ht,hu n hn,hy.1.1 n m,hf,by positivity,?_⟩,hm,hi,?_⟩,h₁,
    fun _ => narrow ⟨hp,h₁.le⟩ hT,hq⟩
  · intro a f ha
    obtain ⟨i,τ,rfl⟩ := hx.covers _ _ _ ha
    exact or_iff_not_imp_left.mpr fun hh => ⟨τ,by rw [hi i τ (lt_of_not_ge hh).le]⟩
  intro j hj hj' a f ha
  exact lt_of_not_ge fun he' => hj' (hd j m hj hm ⟨a,he',f,ha⟩
    ⟨_,hh false,(hy.1.1 n m false).1⟩)

end Corner.SmallRoot
