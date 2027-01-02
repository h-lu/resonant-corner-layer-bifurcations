module
public import Resonant.Strip.Operator

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}
variable {y y₁ : H} {u₂ v₂ : graph S.A} {D D' : graph S.A →L[ℂ] H}
variable {φ ψ : Plane → ℂ} {s₁ : ℂ}


structure Integrates (φ : Plane → ℂ) (s : ℂ) : Prop where
  integrable : Integrable φ meridianMeasure
  eq : (∫ p, φ p ∂meridianMeasure) = s

namespace Integrates

lemma add (hφ : Integrates φ s) (hψ : Integrates ψ s₁) :
    Integrates (fun p => φ p + ψ p) (s + s₁) :=
  ⟨hφ.integrable.add hψ.integrable,by rw [integral_add hφ.integrable hψ.integrable,hφ.eq,hψ.eq]⟩

lemma mul (hφ : Integrates φ s) (a : ℂ) : Integrates (fun p => a * φ p) (a*s) :=
  ⟨hφ.integrable.const_mul _,by rw [integral_const_mul,hφ.eq]⟩

lemma congr (hφ : Integrates φ s) (he : ∀ p, ψ p = φ p) : Integrates ψ s :=
  (funext he).symm ▸ hφ

lemma sum {ι : Type*} [Fintype ι] {φ : ι → Plane → ℂ} {a : ι → ℂ} (h : ∀ i, Integrates (φ i) (a i)) :
    Integrates (fun p => ∑ i, φ i p) (∑ i, a i) := by
  have hi i (_ : i ∈ Finset.univ) := (h i).integrable
  exact ⟨integrable_finsetSum _ hi,by rw [integral_finsetSum _ hi]; simp only [fun i => (h i).eq]⟩

lemma factor (hf : Rep y f) (hg : Rep y₁ g) :
    Integrates (fun p => sesq (f p.1 p.2) (g p.1 p.2)) ⟪y,y₁⟫_ℂ := by
  refine ⟨prod_int hf.mem hg.mem,?_⟩
  rw [L2.inner_def,integral_congr_ae (prod_inner hf hg)]
  rfl

lemma entry_int (hF : Good F) (hu : Represents u₂ U) (hw : Represents v₂ W) (i j : Axis) :
    Integrates (fun p => (F p:ℂ)*sesq (triple U p i) (triple W p j)) ⟪u₂,entry S F i j v₂⟫_ℂ := by
  rw [entry_pair]
  apply ((factor (slot_rep hu i) (hF.rep (slot_rep hw j))).congr)
  intro p
  simp only [sesq,Pi.mul_apply,asWave,slot_at]
  ring

lemma patch_int (d : Valid M h) (hu : Represents u₂ U) (hw : Represents v₂ W) :
    Integrates (fun p => polar (delta S M h p) (triple U p) (triple W p))
      ⟪u₂,patch S M h v₂⟫_ℂ := by
  simp only [patch,sum_apply,inner_sum]
  exact sum fun i => sum fun j => entry_int (d.corrected S i j).good hu hw i j

end Integrates


end Corner.Strip
