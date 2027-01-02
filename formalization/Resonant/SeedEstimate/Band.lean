module
public import Resonant.SeedEstimate.Rate

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def slab (N : ℕ) (a : ℝ) := {x ∈ (shell N).closed | |rho x| ≤ a}

lemma small_slab (ha : 0 < a) : slab N (a/2) ⊆ window N a :=
  fun _ hx => lt_of_le_of_lt hx.2 (half_lt_self ha)

lemma compact (hN : 2 ≤ N) (a : ℝ) : IsCompact (slab N a) :=
  (geometry hN).compact.inter_right (isClosed_le
    ((continuous_norm.sub continuous_const).abs) continuous_const)

lemma Rate.restrict (hf : Rate K n F) (hs : O ⊆ K) : Rate O n F := by
  obtain ⟨P,hP,hp⟩ := hf
  exact ⟨P,hP,hp.mono fun _ h _ hx => h _ (hs hx)⟩

lemma Rate.extend (hf : Rate (slab N a) n F) (hg : Rate (shell N).closed 0 F) (ha : 0 < a) :
    Rate (shell N).closed n F := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  have hb := ((Major.const (inv_nonneg.mpr ha.le)).mul Major.coord).pow n
  refine ⟨_,hP.add (hb.mul hQ),?_⟩
  filter_upwards [hp,hq,self_mem_nhdsWithin] with h hp hq hh x hx
  change 0 < h at hh
  rw [mul_add]
  by_cases ht : |rho x| ≤ a
  · exact (hp _ ⟨hx,ht⟩).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hh.le _) ((hb.mul hQ).pos _)))
  have he : 1 ≤ h * (a⁻¹ * |fast h x|) := by
    rw [fast,abs_div,abs_of_pos hh,mul_left_comm,mul_div_cancel₀ _ hh.ne',
      le_inv_mul_iff₀ ha,mul_one]
    exact le_of_not_ge ht
  have hr := hq x hx
  rw [pow_zero,one_mul] at hr
  rw [← mul_assoc (h^n),← mul_pow]
  exact hr.trans ((le_mul_of_one_le_left (hQ.pos _) (one_le_pow₀ he)).trans
    (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hh.le _) (hP.pos _))))

lemma Rate.bounded (hf : Rate K n F) (hp : ∀ x ∈ K, |p x| ≤ c) (hc : 0 ≤ c) :
    Rate K n (fun h x => p x * F h x) := by
  obtain ⟨P,hP,he⟩ := hf
  refine ⟨_,(Major.const hc).mul hP,?_⟩
  filter_upwards [he] with h he x hx
  rw [abs_mul,mul_left_comm (h^n)]
  exact mul_le_mul (hp _ hx) (he _ hx) (abs_nonneg _) hc

lemma coord_norm (hN : 1 ≤ N) (x : E N) : ‖‖x‖ • pole N‖ = ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg x),unit_iff.mp (Harmonic.pole_mem hN),mul_one]

lemma to_pole (hN : 1 ≤ N) (hx : x ∈ (shell N).closed) :
    ‖x‖ • pole N ∈ (shell N).closed :=
  ShellRadial.scale_closed (Harmonic.pole_mem hN) (closed_bounds hx)

lemma slab_pole (hN : 1 ≤ N) (hx : x ∈ slab N a) : ‖x‖ • pole N ∈ slab N a := by
  refine ⟨to_pole hN hx.1,?_⟩
  rw [rho,coord_norm hN]
  exact hx.2

end Corner.SeedEstimate
