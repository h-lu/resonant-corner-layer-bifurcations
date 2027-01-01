module
public import Resonant.RayEnergy.Jet

@[expose] public noncomputable section
namespace Corner.RayEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}


lemma read_pair (β : Weight B) (T : Frame B k) (hs : s ≠ 0) (ξ : E k) (v : X B) :
    ⟪ξ,Cluster.read β T s v⟫ = s^2 * pair B (put T s ξ) v := by
  change ⟪ξ,take β T s (β.square*v)⟫ = _
  rw [← image_pair β T hs]
  change s^2 * pair B (β.density * put T s ξ) (β.square*v) = _
  rw [← β.mass_left,β.comm,β.mass_sq,Folds.pair_comm]

variable (H : AtChart β U c h u p I T D a s A₀ 0 R)
include H

lemma derived (hx : ‖t • ξ‖ < R) :
    deriv (fun r : ℝ => energyAt B U β.field c h A₀.chart (r • ξ)) t =
      t * ⟪ξ,D ξ⟫ + s^2 * pair B (put T s ξ) (forcing (A₀.sys 0) A₀.scale ξ t) := by
  rw [slope H hx]
  have he : A₀.chart.G 0 (t • ξ) = D (t • ξ) +
      Cluster.read β T s (forcing (A₀.sys 0) A₀.scale ξ t) := by
    change (A₀.sys 0).GR A₀.scale (t • ξ) = _
    rw [(H.presented.real _ hx).output,H.data.eq]
    rfl
  rw [he,map_smul,inner_add_right,real_inner_smul_right,read_pair β T H.data.nz]

lemma coefficient (hr : 0 < R) (ξ : E k) (n : ℕ) :
    physicalCoeff B.d U β.field c h A₀.chart ξ (n+1) =
      ((if n = 1 then ⟪ξ,D ξ⟫ else 0) +
        s^2 * pair B (put T s ξ) (sourceJet (A₀.sys 0) A₀.scale ξ n)) / (n+1).factorial := by
  have hh : ContinuousAt (fun t : ℝ => t • ξ) 0 := continuousAt_id.smul continuousAt_const
  let F := forcing (A₀.sys 0) A₀.scale ξ
  let Q := pair B (put T s ξ)
  have hf : ContDiffAt ℝ ∞ F 0 := (along H hr ξ).smooth
  have he : deriv (fun r : ℝ => energyAt B U β.field c h A₀.chart (r • ξ)) =ᶠ[𝓝 0]
      (fun t => t * ⟪ξ,D ξ⟫ + s^2 * Q (F t)) :=
    (hh.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0:ℝ) • ξ‖ < R))).mono
      fun _ ht => derived H ht
  have hx : ContDiffAt ℝ (n:ℕ∞ω) (fun t : ℝ => t * ⟪ξ,D ξ⟫) 0 :=
    contDiffAt_id.mul contDiffAt_const
  have hy : ContDiffAt ℝ (n:ℕ∞ω) (fun t : ℝ => s^2 * Q (F t)) 0 :=
    contDiffAt_const.mul (Q.contDiff.contDiffAt.comp _ (hf.of_le (by simp)))
  change iteratedDeriv (n+1) (fun r : ℝ => energyAt B U β.field c h A₀.chart (r • ξ)) 0 / _ = _
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,iteratedDeriv_fun_add hx hy,
    iteratedDeriv_mul_const_field,iteratedDeriv_const_mul_field,through Q hf,
    iteratedDeriv_fun_id_zero,ite_mul,one_mul,zero_mul]
  rfl

lemma constant (hr : 0 < R) (ξ : E k) :
    physicalCoeff B.d U β.field c h A₀.chart ξ 0 =
      let w := waveJet (A₀.sys 0) A₀.scale ξ 0
      s^2 * (pair B p w / 2 - pair B (w^2) w / 6) := by
  have h₀ : ‖(0:E k)‖ < R := by simpa
  let w := (A₀.sys 0).wR A₀.scale 0
  let g := A₀.chart.G 0 0
  have hg : take β T s w = 0 := (H.graph h₀).near.self_of_nhds.1
  have he := image_pair β T H.data.nz g w
  rw [hg,inner_zero_right] at he
  have hz : pair B (Cluster.image β T s g) w = 0 :=
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ H.data.nz)
  unfold w g at hz
  change iteratedDeriv 0 (fun r : ℝ => energyAt B U β.field c h A₀.chart (r • ξ)) 0 / _ = _
  simp only [waveJet,path,iteratedDeriv_zero,zero_smul,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [represents H h₀,Cluster.energy,action,Folds.pair_comm ((A₀.sys 0).wR A₀.scale 0),map_sub,sub_apply,hz,
    map_add (pair B),add_apply]
  ring

end Corner.RayEnergy
