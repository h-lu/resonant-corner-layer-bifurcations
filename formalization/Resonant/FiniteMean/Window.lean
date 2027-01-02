module
public import Resonant.FiniteMean.Germ
public import Resonant.FiniteMean.Cut
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

lemma on_window {Q : ℝ → Prop} (hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Q h) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (r/2) (2*r), Q h := by
  obtain ⟨b,hb,hq⟩ := (nhdsGT_basis 0).mem_iff.mp hq
  filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with r hr h hh
  exact hq (show h ∈ Ioo 0 b from ⟨(half_pos hr.1).trans_le hh.1,
    hh.2.trans_lt (by linarith [hr.2])⟩)

lemma on_power (hC : 0 < C) (n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (r/2) (2*r), C*h^((n:ℝ)+1) ≤ r^n := by
  have hc : 0 < C*2^(n+1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hc)] with r hr h hh
  have hp := hr.1
  have he : 0 < h := (half_pos hp).trans_le hh.1
  rw [← Nat.cast_succ,Real.rpow_natCast]
  calc
    _ ≤ C*(2*r)^(n+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he.le hh.2 _) hC.le
    _ = (r*(C*2^(n+1))) * r^n := by rw [mul_pow,pow_succ r]; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hp.le _) ((lt_div_iff₀ hc).mp (by simpa only [one_div] using hr.2)).le

def ErrorAt (d : Data N) (P : Controls → Field N) (F : Controls → Family N)
    (i n : ℕ) (r : ℝ) :=
  ∀ h ∈ Icc (r/2) (2*r), (∀ u, RegularReferenceAt (input d P u) (F u) h) ∧
    ∀ k ≤ i, ∀ l ≤ i,
      SquareJet d (fun u x => logD l (fun t => Corner.residual (input d P u) (F u) t x) h)
        k (r^n)

variable {P : Controls → Field N}

lemma trial_small (B : Coefficients d U K) (hu : Baseline v d D U)
    (hd : Geometry d) (hk : K ⊆ d.Ω) (hp : Bound d.closed 0 (held P))
    (ho : OnRing K (held P)) (i n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ErrorAt d P (B.trial P n) i n r := by
  have hr := B.regular hd hk hu.ref.1 hp ho n
  have hb := B.error (hu.ref.1.mono fun _ hh => hh.2) hu.flat hp ho n
  have he (k l : ℕ) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (r/2) (2*r),
      SquareJet d (fun u x => logD l (fun t => Corner.residual
        (input d P u) (B.trial P n u) t x) h) k (r^n) := by
    obtain ⟨C,hc,hh⟩ := estimates hd hb k l
    filter_upwards [on_window hh,on_power hc n] with r h₁ h₂ h ht
    exact square_mono (h₁ _ ht) (h₂ _ ht)
  filter_upwards [on_window hr,(eventually_all_finite (finite_Iic i)).mpr (fun k _ =>
    (eventually_all_finite (finite_Iic i)).mpr fun l _ => he k l)] with r h₁ h₂ h ht
  exact ⟨h₁ _ ht,fun k hk l hl => h₂ _ hk _ hl _ ht⟩

lemma regular_congr (he : U =ᶠ[𝓝 h] V) (hu : RegularReferenceAt d U h) :
    RegularReferenceAt d V h := by
  refine ⟨he.eq_of_nhds ▸ hu.1,fun x hx => ?_⟩
  apply (hu.2 x hx).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (h,x)).eventually he] with z hz
  exact congrFun (Eq.symm hz) z.2

lemma ErrorAt.congr (hf : ErrorAt d P F i n r)
    (he : ∀ u h, h ∈ Icc (r/2) (2*r) → F u =ᶠ[𝓝 h] G u) : ErrorAt d P G i n r := by
  intro h hh
  obtain ⟨hs,ht⟩ := hf h hh
  refine ⟨fun u => regular_congr (he u h hh) (hs u),fun k hk l hl => ?_⟩
  have heq : (fun u => logs l (Corner.residual (input d P u) (G u)) h) =
      fun u => logs l (Corner.residual (input d P u) (F u)) h :=
    funext fun u => residual_germ _ (he u h hh).symm l
  change SquareJet d (fun u => logs l (Corner.residual (input d P u) (G u)) h) k (r^n)
  rw [heq]
  exact ht k hk l hl


end Corner.FiniteMean
