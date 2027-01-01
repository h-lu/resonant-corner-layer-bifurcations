module
public import Resonant.WeightRank.Bracket

@[expose] public noncomputable section
namespace Corner.WeightRank
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}

theorem weyl (hv : Calibrated v) {s : DataSet B 1 0 (alpha v B.d)}
    {A : SurfaceSpec.Expansion s} (ha : Sharp A)
    (hu : Reference v B.d B.D U) (hw : Expansion v B.d B.D U W) :
    Compare.SurfaceWeyl v B.d B.D W := by
  obtain ⟨C,hC,K,hK,h₀⟩ := bracket hv ha hu hw
  constructor
  · intro b hb
    have ht : Tendsto (fun h => C*(h+b*h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hi : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hi.add (hi.const_mul b)).const_mul C
    refine ⟨K*(1+b)/(2*Real.pi)^(N-1),by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,h₀,ht.eventually (ge_mem_nhds (half_pos one_pos))]
      with h hh h₀ hc
    change 0 < h at hh
    apply h₀ _ (by positivity) hc
    rw [Real.rpow_sub hh,Real.rpow_one,Real.rpow_natCast,mul_pow]
    apply le_of_eq
    field_simp
  intro ε he
  have hp := mass_pos s
  let b := min (1/(4*C)) (ε * mass B (alpha v B.d)/(2*K))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b*(4*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : b*(2*K) ≤ ε * mass B (alpha v B.d) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₀,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)]
    with h hh h₀ hl
  change 0 < h at hh
  change h ≤ b at hl
  apply h₀ _ hb.le (by linarith only [h₁,mul_le_mul_of_nonneg_left hl hC.le])
  rw [mul_left_comm,normalize hv B hh]
  linarith only [h₂,mul_le_mul_of_nonneg_left hl hK.le]

theorem reduce (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W)
    (hsharp : ∀ (B : Sheet N) {ρ : Field N} {s : DataSet B 1 0 ρ}
      (A : SurfaceSpec.Expansion s), Sharp A) :
    Comparison v d D U W := by
  refine Compare.complete hv hd hl hu fun hne => ⟨CompareLevel.model hv hd hl hne hu hw,?_⟩
  let B : Sheet N := ⟨d,D,hd,hl⟩
  obtain ⟨A⟩ := SurfaceSpec.expansion (data hv B hne)
  exact weyl hv (hsharp B A) hu hw

end Corner.WeightRank
