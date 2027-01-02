module
public import Resonant.SliceForm.Result

@[expose] public noncomputable section
namespace Corner.Compare
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
open Folds Reduce
variable {B₀ : Base N} {i j k m₀' : ℕ} {f₀ g₀ : Field N}

theorem empty (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hD : D = ∅) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ l, Level d h (U h) l → b ≤ l := by
  obtain ⟨T⟩ := collar hd
  have hp := hd.tube.1
  obtain ⟨χ,hg⟩ := RefBuild.gate_exists (show 0 < d.r₀/4 by positivity)
    (show d.r₀/4 < d.r₀/2 by linarith)
  have hχ := cutoff (d := d) (by positivity) hg (by linarith)
  obtain ⟨δ,hδ,K,hK,hf⟩ := SliceForm.fibre hv hd T hl hu hχ
  obtain ⟨B,hb⟩ := Virial.bounds hd T
  obtain ⟨c,hc,C,hC,hs⟩ := Counting.lower hd hu.1 hu.2.2.1
  obtain ⟨M,hM,hm⟩ := Virial.moment_bound (U := U) hd hc hC
  have hmin := lt_min (show (0:ℝ) < 1 by norm_num) hδ
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h => h * (B*(C+2))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using h₀.mul_const (B*(C+2))
  have hk : Tendsto (fun h => K*h^2*M) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((h₀.pow 2).const_mul K).mul_const M)
  refine ⟨_,hmin,?_⟩
  filter_upwards [hs,hf,ht.eventually (gt_mem_nhds hc),hk.eventually (gt_mem_nhds hmin)]
    with h hs hf ht hk l hψ
  obtain ⟨ψ,hψ⟩ := hψ
  by_contra! he
  have h₁ := SliceForm.global hs hb (le_of_lt ht) hv hl hχ.cut hf hK he.le hψ
  have hr : rest T D v χ h ψ = ψ := by
    funext x
    have ho : x ∉ d.tube D (window d) := by rintro ⟨y,hy,_⟩; simp [hD] at hy
    rw [rest,Pi.sub_apply,Compression.project,lift_out T ho,sub_zero]
  dsimp only at h₁
  rw [hr,hψ.2.1,mul_one] at h₁
  exact (not_le.mpr hk) (h₁.trans (mul_le_mul_of_nonneg_left
    (hm _ hs _ (he.le.trans (min_le_left ..)) _ hψ) (by positivity)))


end Corner.Compare
