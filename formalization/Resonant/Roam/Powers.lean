module
public import Resonant.Roam.Rate

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

variable {t : ι → ℝ}

lemma Sheet.force (J : Sheet v S R) (hc : Moderate l h c) (hh : Tendsto h l (𝓝[>] 0))
    (hp : Picks l S P Λ) (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1) :
    SmallJets l P (fun i => c i*h i*t i^2) (resR R P Λ h) := by
  obtain ⟨K,hK⟩ := hc
  refine J.res_small hp hh (-K) ?_
  filter_upwards [hK,ht,hh.eventually (Ioo_mem_nhdsGT one_pos)] with i hi ht hh
  rw [Real.rpow_neg hh.1.le,inv_inv,abs_mul,abs_mul,abs_of_pos hh.1,abs_of_pos (pow_pos ht.1 _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.1.le)
    (pow_le_one₀ ht.1.le ht.2)).trans ((mul_le_of_le_one_right (abs_nonneg _) hh.2.le).trans hi)

structure Tight (l : Filter ι) (S : Set (Data N)) (Λ : ι → Set (E N)) (R : Refs N) (s : ℝ)
    (h : ι → ℝ) (P : ι → Data N) (A : ι → Field N) : Prop where
  small : Tendsto h l (𝓝[>] 0)
  pos : 0 < s
  picks : Picks l S P Λ
  solves : ∀ᶠ i in l, Solves (P i) (h i) (A i)
  close : ∀ᶠ i in l, SupLE (P i) (diffR R P Λ A h i) (h i^(1+s))

lemma Tight.coarse (H : Tight l S Λ R s h P A) :
    ∀ᶠ i in l, SupLE (P i) (diffR R P Λ A h i) (h i) := by
  filter_upwards [H.small.eventually (Ioo_mem_nhdsGT one_pos),H.close] with i hi he x hx
  apply (he x hx).trans
  simpa using Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le
    (show (1:ℝ) ≤ 1+s from le_add_of_nonneg_right H.pos.le)

def wt (P : ι → Data N) (a : ι → E N) (h : ι → ℝ) := fun i => weight (P i) (h i) (a i)

lemma Window.moderate (W : Window l P a h) : Moderate l h (wt P a h) := by
  obtain ⟨S,hs,hp⟩ := W.stream
  obtain ⟨C,_,hC⟩ := Mobile.gaps hs 0
  refine ⟨-2,?_⟩
  filter_upwards [hp,W.inside 0,W.small.eventually (Ioo_mem_nhdsGT
    (show 0 < 1/(|C|+1) by positivity))] with i hpi hi hh
  have hx : a i ∈ (P i).Ω := by simpa using hi 0 (by simp)
  have hq : |(P i).q (a i)| ≤ |C| :=
    by simpa [Real.norm_eq_abs] using (hC _ hpi _ (subset_closure hx)).trans (le_abs_self _)
  have hb := (lt_div_iff₀ (by positivity : 0 < |C|+1)).mp hh.2
  have hp := hh.1
  have h1 : h i ≤ 1 := by nlinarith [abs_nonneg C]
  rw [wt,abs_of_pos (zero_lt_one.trans_le (weight_ge (P i) _ hp)),weight,Real.rpow_neg hp.le,
    Real.rpow_two]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq hp.le]

lemma Window.change (W : Window l P a h) (L : ℝ) :
    ∃ K > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ L →
      weight (P i) (h i) (a i) ≤ weight (P i) (h i) (a i+h i • x) + K := by
  obtain ⟨S,hs,hp⟩ := W.stream
  obtain ⟨K,_,hK⟩ := Mobile.gaps hs 1
  refine ⟨(|K|+1)*|L|+1,by positivity,?_⟩
  filter_upwards [W.inside |L|,W.pos,hp] with i hi hh hpi x hx
  have hg := (hs.1 _ hpi).gap_smooth
  have he : ‖zoom (a i) (h i) (P i).q x - zoom (a i) (h i) (P i).q 0‖ ≤
      (h i*(|K|+1))*‖x-0‖ := by
    apply (convex_closedBall (0:E N) |L|).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      _ _ (mem_closedBall_self (abs_nonneg L)) (mem_closedBall_zero_iff.mpr (hx.trans (le_abs_self L)))
    · intro z hz
      exact ((hg _ (subset_closure (hi z (mem_closedBall_zero_iff.mp hz)))).comp
        (f := fun w => a i+h i • w) z (by fun_prop)).differentiableAt (by simp)
    · intro z hz
      rw [fd_zoom,norm_smul,Real.norm_eq_abs,abs_of_pos hh,← norm_iteratedFDeriv_one]
      exact mul_le_mul_of_nonneg_left ((hK _ hpi _ (subset_closure (hi z
        (mem_closedBall_zero_iff.mp hz)))).trans (by linarith [le_abs_self K])) hh.le
  simp only [zoom,smul_zero,add_zero,sub_zero,Real.norm_eq_abs] at he
  rw [abs_sub_comm] at he
  have hl := (abs_sub_abs_le_abs_sub _ _).trans (he.trans (mul_le_mul_of_nonneg_left
    (hx.trans (le_abs_self L)) (by positivity)))
  simp only [weight]
  field_simp
  linarith

namespace Window
variable (W : Window l P a h)
include W

lemma factor_mid (s : ℝ) (n : ℕ) :
    Moderate l h (fun i => factor s n (h i) (wt P a h i)) := by
  obtain ⟨K,hK⟩ := (W.moderate.pow n W.small).mul (Moderate.rpow W.small (-(1+s))) W.small
  refine ⟨K,?_⟩
  filter_upwards [hK,W.pos] with i hi hp
  rwa [factor,div_eq_mul_inv,← Real.rpow_neg hp.le]

lemma inv_mem : ∀ᶠ i in l, (wt P a h i)⁻¹ ∈ Ioc 0 1 := by
  filter_upwards [W.pos] with i hi
  have hw : 1 ≤ wt P a h i := weight_ge _ _ hi
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hw),inv_le_one_of_one_le₀ hw⟩

lemma inner : Ratio l P a h (fun i => length (h i) (wt P a h i))
    (fun i => (wt P a h i)⁻¹) := by
  have ht : Tendsto (fun i => length (h i) (wt P a h i)) l (𝓝[>] 0) := by
    have hp : ∀ᶠ i in l, 0 < length (h i) (wt P a h i) :=
      (W.inv_mem.and W.pos).mono fun _ hi => mul_pos hi.1.1 hi.2
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hp.mono fun _ hi => hi.le) ?_ W.zero,hp⟩
    filter_upwards [W.inv_mem,W.pos] with i hi hp
    exact mul_le_of_le_one_left hp.le hi.2
  refine ⟨⟨W.stream,ht,?_⟩,W.small,W.inv_mem.mono fun _ hi => ⟨rfl,hi⟩,⟨1,?_⟩⟩
  · intro L
    filter_upwards [W.inside L,W.inv_mem] with i hi hp x hx
    rw [length,mul_comm,mul_smul]
    apply hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans hx
  · filter_upwards [W.pos,W.inv_mem] with i hp hi
    rw [abs_mul,abs_div,abs_of_pos hi.1,abs_of_pos hp,div_mul_eq_mul_div,mul_div_assoc]
    rw [wt,inv_mul_le_iff₀ (zero_lt_one.trans_le (weight_ge (P i) (a i) hp)),mul_one]
    exact le_add_of_nonneg_left zero_le_one

end Window

end Corner.Roam
