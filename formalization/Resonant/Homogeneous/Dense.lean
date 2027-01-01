module
public import Resonant.Homogeneous.Test

@[expose] public noncomputable section
namespace Corner.Homogeneous
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

lemma error_estimate (hN : 3 ≤ N) (hf : Continuous f) (ho : Misses f)
    {g : C(E N,ℝ)} (hg : g ∈ Poly N) (hb : ∀ x ∈ sphere N, ‖g x - f x‖ < a) :
    br f f ≤ a^2 * mass N := by
  have h := poly_orth hN hf ho hg
  let p : Field N := g
  have hp : Continuous p := g.continuous
  have he : br (p-f) (p-f) = br p p + br f f := by
    rw [br_sub (by omega) hp hf (hp.sub hf),br_comm,br_comm f,br_sub (by omega) hp hf hp,
      br_sub (by omega) hp hf hf,br_comm f p,show br p f = 0 from h]
    ring
  apply le_trans (le_add_of_nonneg_left (br_nonneg p))
  rw [← he,mass_eq]
  have hm := ShellPolar.finite (N := N) (by omega)
  have hs : area N (sphere N) < ⊤ := by
    simpa [Measure.restrict_apply_univ] using (measure_lt_top ((area N).restrict (sphere N)) univ)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hs
  intro x hx
  simp only [Pi.mul_apply,Pi.sub_apply,← sq,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx).le _

lemma zero_square (hN : 3 ≤ N) (hf : Continuous f) (ho : Misses f) : br f f = 0 := by
  apply le_antisymm _ (br_nonneg _)
  have hh : Tendsto (fun a : ℝ => a^2 * mass N) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_iff_continuousAt.mp (show Continuous (fun a : ℝ => a^2 * mass N)
      from by fun_prop) 0).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply ge_of_tendsto hh
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  obtain ⟨g,hg,he⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (poly_separates N) ⟨f,hf⟩ compact (show 0 < a from ha)
  exact error_estimate hN hf ho hg he

lemma angle_cont (hf : ContinuousOn f (sphere N)) : ContinuousOn (angle f) (shell N).closed := by
  apply hf.comp _ (fun _ hx => direction_mem (closed_ne hx))
  exact (continuousOn_id.norm.inv₀ (fun _ hx => norm_ne_zero_iff.mpr (closed_ne hx))).smul continuousOn_id



lemma pointwise (hN : 2 ≤ N) (hf : ContinuousOn f (sphere N)) (hz : br f f = 0) :
    ∀ x ∈ sphere N, f x = 0 := by
  intro x hx
  by_contra hn
  have hc := (angle_cont hf).mul (angle_cont hf)
  have h₁ : (∫ y in (shell N).Ω, (angle f * angle f) y) =
      radialInt N (fun _ => 1) * br f f := by
    apply separate hN hc
    intro y hy t ht
    simp only [Pi.mul_apply,one_mul,angle_radial hy (show 0 < 1+t by linarith [ht.1])]
  have h₂ : 0 < ∫ y in (shell N).Ω, (angle f * angle f) y := by
    have hi := (hc.integrableOn_compact (μ := volume) (geometry hN).compact).mono_set subset_closure
    rw [setIntegral_pos_iff_support_of_nonneg_ae (f := angle f * angle f)
      (Eventually.of_forall (fun y => mul_self_nonneg (angle f y))) hi]
    have hu := shell_open.mem_nhds (inside hx)
    have he : angle f x = f x := by simpa using angle_radial (p := f) hx zero_lt_one
    have ha : (angle f * angle f) x ≠ 0 := by rw [Pi.mul_apply,he]; exact mul_ne_zero hn hn
    exact volume.measure_pos_of_mem_nhds (inter_mem
      ((hc.continuousAt (mem_of_superset hu subset_closure)).eventually_ne ha) hu)
  rw [hz,mul_zero] at h₁
  exact h₂.ne' h₁

theorem complete (hN : 3 ≤ N) (hf : ContinuousOn f (sphere N))
    (ho : ∀ l p, Solid l p → br p f = 0) : ∀ x ∈ sphere N, f x = 0 := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq compact.isClosed
    (⟨_,hf.domRestrict⟩ : C(↥(sphere N),ℝ))
  have he : EqOn g f (sphere N) := fun x hx => DFunLike.congr_fun hg ⟨x,hx⟩
  have hm : Misses g := by
    apply misses hN g.continuous
    intro l p hp
    rw [br_comm,br_congr _ _ _ he,br_comm,ho _ _ hp]
  intro x hx
  rw [← he hx]
  exact pointwise (by omega) g.continuous.continuousOn (zero_square hN g.continuous hm) x hx


end Corner.Homogeneous
