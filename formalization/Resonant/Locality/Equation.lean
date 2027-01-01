module
public import Resonant.Locality.Pair
public import Resonant.Zoom.Flat

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Flatten
variable {τ : ι → ℝ} {X : ι → E N} {Y : ι → E N} {σ : ι → ℝ}

lemma near_surface (hd : Geometry d) (hy : y ∈ d.surface)
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    ∀ᶠ i in l, y+τ i • X i ∈ d.closed :=
  ((move hh hx y).eventually (hd.isOpen.eventually_mem (hd.surface_subset hy))).mono
    fun _ hi => subset_closure hi

lemma flat_error (hd : Geometry d) (hy : y ∈ d.surface) (hu : Reference v d D U)
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => residual d U (τ i) (y+τ i • X i) / (τ i)^k) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hh.mono_right nhdsWithin_le_nhds)
  filter_upwards [near_surface hd hy hh hx,hh.eventually eventually_mem_nhdsWithin,
    hh.eventually (residual_value hu.2.1 (k+1))] with i hi hp hu
  have hτ : 0 < τ i := hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hτ k),div_le_iff₀ (pow_pos hτ k)]
  exact (hu _ hi).trans_eq (by rw [Real.rpow_add_one hτ.ne',Real.rpow_natCast,mul_comm])

lemma state_equation (hd : Geometry d) (hh : 0 < h) (hx : x ∈ d.closed)
    (hs : Smooth d.closed (U h)) :
    ContDiffAt ℝ 2 (stateAt d U h) x ∧
    h^2 * Lap (stateAt d U h) x =
      (stateAt d U h x)^2 - (d.q x)^2 / h^2 - h*Lap d.p x - residual d U h x := by
  have hu : ContDiffAt ℝ 2 (U h) x := (hs _ hx).of_le (by simp)
  have hp : ContDiffAt ℝ 2 d.p x := (hd.mean_smooth _ hx).of_le (by simp)
  have he : stateAt d U h = fun z => h⁻¹ * (U h z - d.p z) := by
    ext z
    rw [stateAt,inv_mul_eq_div]
  rw [he]
  refine ⟨contDiffAt_const.mul (hu.sub hp),?_⟩
  rw [lap_mul _ (hu.sub hp),lap_sub hu hp,residual,F]
  field_simp
  ring

def remainder (d e : Data N) (U V : Family N) (k : ℕ) (h : ℝ) (z : E N) :=
  (d.q z - e.q z)/h^(k+2)*(d.q z + e.q z) + h*((Lap d.p z-Lap e.p z)/h^k) +
    (residual d U h z/h^k - residual e V h z/h^k)

lemma difference_eq (hd : Geometry d) (he : Geometry e) (k : ℕ)
    (hh : 0 < h) (hx : y+h • x ∈ d.closed) (hy : y+h • x ∈ e.closed)
    (hs : Smooth d.closed (U h)) (ht : Smooth e.closed (V h)) :
    ContDiffAt ℝ 2 (difference d e U V k y h) x ∧
    Lap (difference d e U V k y h) x =
      (stateAt d U h (y+h • x) + stateAt e V h (y+h • x)) * difference d e U V k y h x -
        remainder d e U V k h (y+h • x) := by
  obtain ⟨h₁,h₂⟩ := state_equation hd hh hx hs
  obtain ⟨h₃,h₄⟩ := state_equation he hh hy ht
  refine ⟨((h₁.sub h₃).comp (f := fun z => y+h • z) x (by fun_prop)).div_const _,?_⟩
  have heq : difference d e U V k y h =
      fun z => (h^k)⁻¹ * zoom y h (fun u => stateAt d U h u - stateAt e V h u) z := by
    funext z
    rw [difference,zoom,inv_mul_eq_div]
  conv_lhs => rw [heq,sample_lap (h₁.sub h₃),lap_sub h₁ h₃,mul_sub,h₂,h₄]
  rw [difference,remainder,pow_add]
  field_simp
  ring
end Corner.Locality
