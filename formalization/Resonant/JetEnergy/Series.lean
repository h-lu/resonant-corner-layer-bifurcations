module
public import Resonant.JetEnergy.Source

@[expose] public noncomputable section
namespace Corner.JetEnergy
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
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy

def coeff (P : Cluster.System B k) (c : ℝ) (ξ : E k) : ℕ → ℝ
  | 2 => ⟪ξ,P.block ξ⟫ / 2
  | 3 => c * pair B (input P ξ ^ 2) (input P ξ) / 3
  | 4 => -(c * pair B (input P ξ ^ 2) (response P ξ)) / 2
  | _ => 0

lemma positive (P : Cluster.System B k) (c : ℝ) (ξ : E k) (hn : n ≤ 3) :
    coeff P c ξ (n+1) = ((if n = 1 then ⟪ξ,P.block ξ⟫ else 0) +
      c * pair B (input P ξ) (leading P ξ n)) / (n+1).factorial := by
  interval_cases n
  · simp [coeff,leading]
  · norm_num [coeff,leading,Nat.factorial]
  · norm_num [coeff,leading,Nat.factorial,smul_eq_mul,Folds.pair_comm (input P ξ)]
    ring
  · norm_num [coeff,leading,Nat.factorial,smul_eq_mul,sq,pair_mul]
    ring

def Present (β : Weight B) (U : Family N) (c : Line) (h : ℝ) (I : Set ℝ)
    (A₀ : ChartData B k) :=
  ∃ u p T D a s, ∃ R > 0, AtChart β U c h u p I T D a s A₀ 0 R

namespace Present

variable (H : Present β U c h I A₀)
include H

lemma smooth : ContDiffAt ℝ ∞ (energyAt B U β.field c h A₀.chart) 0 := by
  obtain ⟨_,_,_,_,_,_,_,hr,h⟩ := H
  exact RayEnergy.smooth h (by simpa)

lemma near (ξ : E k) : RealPath (A₀.sys 0) A₀.scale ξ := by
  obtain ⟨_,_,_,_,_,_,_,hr,h⟩ := H
  exact along h hr ξ

lemma origin (ξ : E k) :
    physicalCoeff B.d U β.field c h A₀.chart ξ 0 =
      let w := RayEnergy.waveJet (A₀.sys 0) A₀.scale ξ 0
      c h * (pair B (A₀.sys 0).error w / 2 - pair B (w^2) w / 6) := by
  obtain ⟨_,_,_,_,_,_,_,hr,H⟩ := H
  rw [RayEnergy.constant H hr,H.data.square,H.data.eq]
  rfl

lemma difference (ξ : E k) (hn : n ≤ 3) :
    physicalCoeff B.d U β.field c h A₀.chart ξ (n+1) - coeff (A₀.sys 0) (c h) ξ (n+1) =
      c h * pair B (input (A₀.sys 0) ξ)
        (sourceJet (A₀.sys 0) A₀.scale ξ n - leading (A₀.sys 0) ξ n) / (n+1).factorial := by
  obtain ⟨_,_,_,_,_,_,_,hr,H⟩ := H
  rw [RayEnergy.coefficient H hr,positive _ _ _ hn,H.data.square,← sub_div,map_sub,mul_sub,H.data.eq]
  simp only [input,Cluster.system,add_sub_add_left_eq_sub]

end Present

end Corner.JetEnergy
