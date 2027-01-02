module
public import Resonant.FieldEnergy.Remainder

@[expose] public noncomputable section
namespace Corner.FieldEnergy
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
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}

def entry (d : Data N) (U : Family N) (b : Field N) (c : Line)
    (h : ℝ) (e : Fin k → Field N) (i j : Fin k) :=
  weighted d b c h (e i) (Tphys d U b h (e j))

lemma matrix (H : Present β U c h I A₀) (i j : Fin k) :
    entry B.d U β.field c h (A₀.basis 0) i j =
      ⟪Cluster.axis i,((A₀.sys 0).block (Cluster.axis j))⟫ := by
  obtain ⟨u,p,T,D,a,s,r,_,H⟩ := H
  have ha := H.data.selected.gap.inv.put s (Cluster.axis j)
  have ht := weight_real β (action_real H.data.selected.gap.pos H.data.reg H.data.base
    (H.basis.classical j) (H.basis.rep j) ha)
  rw [β.cancel] at ht
  change coeffs B.d β.field c h (A₀.basis 0) (Tphys B.d U β.field h (A₀.basis 0 j)) i = _
  unfold Tphys
  rw [coeffs_rep (β := β) H.data.square H.data.nz H.basis.rep ht,duality H.data.nz H.data.selected.gap.ortho,
    H.data.eq,inner_axis]
  rfl

def quadratic (M : Fin k → Fin k → ℝ) (ξ : E k) :=
  ∑ i, ξ i * ∑ j, ξ j * M i j

lemma read_block (H : Present β U c h I A₀) (ξ : E k) :
    ⟪ξ,(A₀.sys 0).block ξ⟫ =
      quadratic (entry B.d U β.field c h (A₀.basis 0)) ξ := by
  conv_lhs => rw [← split_axis ξ]
  rw [sum_inner,quadratic,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,inner_sum]
  simp_rw [map_smul,real_inner_smul_right,matrix H]

lemma read_model (P : Packets.System ν₀ 𝓜 h) (hF : MFrame ν₀ 𝓜 h I 𝓔) (ξ : E k) :
    packetForm ν₀ 𝓜 h (packetSum 𝓔 ξ) (packetSum 𝓔 ξ) =
      quadratic (fun i j => packetForm ν₀ 𝓜 h (𝓔 i) (𝓔 j)) ξ := by
  have he := hF.2.1
  have hx := Packets.combination he ξ
  rw [PacketFrame.form_sum P he _ hx,quadratic]
  apply Finset.sum_congr rfl
  intro i _
  rw [PacketFrame.form_swap P (he i) hx,PacketFrame.form_sum P he ξ (he i)]
  simp_rw [fun j => PacketFrame.form_swap P (he i) (he j)]

lemma quadratic_bound {A A' : Fin k → Fin k → ℝ} (hA : ∀ i j, |A i j - A' i j| ≤ ε)
    (hξ : ‖ξ‖ ≤ 1) :
    |quadratic A ξ - quadratic A' ξ| ≤ (k:ℝ)^2 * ε := by
  have hs (i : Fin k) : |ξ i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le ξ i).trans hξ
  unfold quadratic
  rw [← Finset.sum_sub_distrib,sq,mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  suffices ∀ i, |ξ i * (∑ j, ξ j * A i j) - ξ i * (∑ j, ξ j * A' i j)| ≤ k * ε from
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => this i)).trans_eq (by simp [nsmul_eq_mul])
  intro i
  rw [← mul_sub,abs_mul,← Finset.sum_sub_distrib]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hs i)).trans
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ε (fun j _ => ?_)).trans_eq (by simp [nsmul_eq_mul]))
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs j)).trans (hA i j)

end Corner.FieldEnergy
