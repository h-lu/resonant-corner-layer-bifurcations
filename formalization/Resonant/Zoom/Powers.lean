module
public import Resonant.Zoom.Gain

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



variable {t : ι → ℝ}

def Moderate (l : Filter ι) (h c : ι → ℝ) :=
  ∃ K : ℝ, ∀ᶠ i in l, |c i| ≤ h i^K

lemma Moderate.mul (hc : Moderate l h c) (hr : Moderate l h r)
    (hh : Tendsto h l (𝓝[>] 0)) : Moderate l h (fun i => c i*r i) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hr
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb,hh.eventually eventually_mem_nhdsWithin] with i ha hb hp
  have hi : 0 < h i := hp
  rw [abs_mul,Real.rpow_add hi]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

lemma Moderate.pow (hc : Moderate l h c) (j : ℕ) (hh : Tendsto h l (𝓝[>] 0)) :
    Moderate l h (fun i => c i^j) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a*j,?_⟩
  filter_upwards [ha,hh.eventually eventually_mem_nhdsWithin] with i ha hp
  have hi : 0 < h i := hp
  rw [abs_pow,Real.rpow_mul_natCast hi.le]
  exact pow_le_pow_left₀ (abs_nonneg _) ha _

lemma Moderate.rpow (hh : Tendsto h l (𝓝[>] 0)) (K : ℝ) :
    Moderate l h (fun i => h i^K) :=
  ⟨K,(hh.eventually eventually_mem_nhdsWithin).mono fun _ hi =>
    (abs_of_pos (Real.rpow_pos_of_pos hi K)).le⟩

lemma Moderate.force (hc : Moderate l h c) (hh : Tendsto h l (𝓝[>] 0))
    (hr : ResidualFlat d R) (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1) :
    SmallJets l d (fun i => c i*h i*t i^2) (residual d R ∘ h) := by
  obtain ⟨K,hK⟩ := hc
  refine residual_small hr hh (-K) ?_
  filter_upwards [hK,ht,hh.eventually (Ioo_mem_nhdsGT one_pos)] with i hi ht hh
  rw [Real.rpow_neg hh.1.le,inv_inv,abs_mul,abs_mul,abs_of_pos hh.1,abs_of_pos (pow_pos ht.1 _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.1.le)
    (pow_le_one₀ ht.1.le ht.2)).trans ((mul_le_of_le_one_right (abs_nonneg _) hh.2.le).trans hi)

def wt (d : Data N) (a : ι → E N) (h : ι → ℝ) := fun i => weight d (h i) (a i)

lemma weight_ge (d : Data N) (x : E N) (h : 0 < s) : 1 ≤ weight d s x :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) h.le)

lemma Window.moderate (W : Window l d a h) : Moderate l h (wt d a h) := by
  obtain ⟨C,hC⟩ := W.geom.compact.exists_bound_of_continuousOn
    (Barriers.gap_cont W.geom)
  refine ⟨-2,?_⟩
  filter_upwards [W.inside 0,W.small.eventually (Ioo_mem_nhdsGT
    (show 0 < 1/(|C|+1) by positivity))] with i hi hh
  have hx : a i ∈ d.Ω := by simpa using hi 0 (by simp)
  have hq : |d.q (a i)| ≤ |C| :=
    (Real.norm_eq_abs _).symm.le.trans ((hC _ (subset_closure hx)).trans (le_abs_self _))
  have hb := (lt_div_iff₀ (by positivity : 0 < |C|+1)).mp hh.2
  have hp := hh.1
  have h1 : h i ≤ 1 := by nlinarith [abs_nonneg C]
  rw [wt,abs_of_pos (zero_lt_one.trans_le (weight_ge d _ hp)),weight,Real.rpow_neg hp.le,
    Real.rpow_two]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq hp.le]

structure Tight (l : Filter ι) (d : Data N) (R : Family N) (s : ℝ)
    (h : ι → ℝ) (A : ι → Field N) : Prop where
  small : Tendsto h l (𝓝[>] 0)
  pos : 0 < s
  solves : ∀ᶠ i in l, Solves d (h i) (A i)
  close : ∀ᶠ i in l, SupLE d (error R A h i) (h i^(1+s))

lemma Tight.coarse (H : Tight l d R s h A) :
    ∀ᶠ i in l, SupLE d (error R A h i) (h i) := by
  filter_upwards [H.small.eventually (Ioo_mem_nhdsGT one_pos),H.close] with i hi he x hx
  apply (he x hx).trans
  simpa using Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le
    (show (1:ℝ) ≤ 1+s from le_add_of_nonneg_right H.pos.le)


end Corner.Zoom

