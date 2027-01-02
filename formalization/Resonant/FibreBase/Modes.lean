module
public import Resonant.FibreBase.Elliptic

@[expose] public noncomputable section
namespace Corner.FibreBase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming area)

lemma norming_pos (k j : ℕ) (hh : 0 < h) : 0 < norming k j h :=
  div_pos (BandTransfer.density_pos _ hh) (FibreVolume.positive j)

lemma norming_eq (k j : ℕ) (h : ℝ) :
    norming k j h = 1/(period^k * h * FibreVolume.area j) := by
  simp [norming,density,div_eq_mul_inv,mul_comm]

lemma large (k j : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 ≤ norming k j h := by
  have hh : Tendsto (fun h : ℝ => period^k*h*FibreVolume.area j) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht.const_mul (period^k)).mul_const (FibreVolume.area j)
  filter_upwards [hh.eventually (Iic_mem_nhds one_pos),eventually_mem_nhdsWithin] with h hs ht
  rw [norming_eq,one_le_div (mul_pos (mul_pos (pow_pos Meridian.positive k) ht)
    (FibreVolume.positive j))]
  exact hs

structure Modes (β : Weight B) (U : Family N) (R : Regime ι) (c : Line) (L : ℝ)
    (ℓ : ι → ℝ) (W : ι → X B) (F : ι → Field N) : Prop where
  scale : ∀ᶠ i in R.l, 1 ≤ c (R.h i)
  level : ∀ᶠ i in R.l, |ℓ i| ≤ L
  mode : ∀ᶠ i in R.l, WMode B.d U β.field c (R.h i) (ℓ i) (F i)
  reg : ∀ᶠ i in R.l, Smooth B.d.closed (F i)
  rep : ∀ᶠ i in R.l, Reduce.Realizes B (F i) (W i)

namespace Modes
variable (H : Modes β U R c L ℓ W F)
include H

lemma bound : Cost R false (fun i => embed β (W i)) := by
  apply constant_rate (S := 1)
  filter_upwards [H.scale,H.mode,H.rep] with i hs he hr
  have hm := he.2.1
  rw [weighted_real β _ _ hr hr,← DirectTransfer.inner,real_inner_self_eq_norm_sq] at hm
  refine le_of_sq_le_sq ?_ zero_le_one
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖embed β (W i)‖)]

lemma jets (E : Prepared G U R) (n : ℕ) : Away.Jets R false n W := by
  have hl := constant_rate (S := L) (H.level.mono fun _ h => (Real.norm_eq_abs _).le.trans h)
  apply elliptic E hl H.bound (Mixed.zero_jets B R false)
  filter_upwards [H.mode,H.rep,E.regular] with i hm hr ht
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  rw [zero_add,← A.ref_eq ht]
  exact A.eigen hm hr

end Modes

lemma Modes.flat (H : Modes β U R c L ℓ W F) (E : Prepared G U R) (hd : Label B.d D)
    (hs : LogTail.Safe β U D L) (hb : 0 < b) :
    FlatOnSet R (fun i => LogTail.exterior B.d D b (R.h i)) F := by
  intro K
  obtain ⟨n,hn⟩ := times_power (H.jets E 0).value K
  filter_upwards [H.mode,H.level,H.scale,H.rep,E.regular,hn,
    R.down.eventually (hs.exterior hd hb n)] with i hm hl hc hr hi ht he x hx
  let t := Real.sqrt (c (R.h i) / density N (R.h i))
  have hp := BandTransfer.density_pos N hi.pos
  have hs' : 0 < t := Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans_le hc) hp)
  have h₁ : density N (R.h i) * t^2 = c (R.h i) := by
    unfold t
    rw [Real.sq_sqrt (div_nonneg (zero_le_one.trans hc) hp.le)]
    field_simp
  have hw : SupLE B.d (t • F i) (t * ‖W i‖) := by
    intro z hz
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs',hr ⟨z,hz⟩,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((W i).norm_coe_le_norm _) hs'.le
  rw [← Real.rpow_natCast] at ht
  have hx' := he hi _ hl _ (scalar_mode hm (c₀ := density N) h₁) _ (by positivity) hw x hx.1 hx.2
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs',mul_left_comm] at hx'
  exact (le_of_mul_le_mul_left hx' hs').trans ht

end Corner.FibreBase
