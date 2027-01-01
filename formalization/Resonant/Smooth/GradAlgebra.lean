module
public import Resonant.Smooth.Subspace

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}
variable {A B' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {I : Opens ℝ} {t : ℝ} {u v : ℝ → X P}


lemma ext_add (z w : X P) : extn (z+w) = extn z + extn w := by
  ext x
  by_cases hx : x ∈ P.d.closed <;> simp [extn,hx]
lemma ext_sub (z w : X P) : extn (z-w) = extn z - extn w := by
  ext x
  by_cases hx : x ∈ P.d.closed <;> simp [extn,hx]
lemma ext_mul (z w : X P) : extn (z*w) = extn z * extn w := by
  ext x
  by_cases hx : x ∈ P.d.closed <;> simp [extn,hx]
lemma ext_smul (c : ℝ) (z : X P) : extn (c • z) = c • extn z := by
  ext x
  by_cases hx : x ∈ P.d.closed <;> simp [extn,hx]
lemma ext_zero (P : Base N) : extn (0 : X P) = 0 := by
  ext x
  by_cases hx : x ∈ P.d.closed <;> simp [extn,hx]

lemma Grad.zero (P : Base N) : Grad (0 : X P) (fun _ => 0) := by
  intro x _
  simp [ext_zero,D]

lemma Grad.add (h : Grad z p) (k : Grad w q) : Grad (z+w) (fun i => p i + q i) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  obtain ⟨h₃,h₄⟩ := k x hx
  rw [ext_add]
  refine ⟨h₁.add h₃,fun i => ?_⟩
  rw [D,fderiv_add h₁ h₃,add_apply,ext_add,Pi.add_apply,← h₂ i,← h₄ i]; rfl

lemma Grad.sub (h : Grad z p) (k : Grad w q) : Grad (z-w) (fun i => p i - q i) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  obtain ⟨h₃,h₄⟩ := k x hx
  rw [ext_sub]
  refine ⟨h₁.sub h₃,fun i => ?_⟩
  rw [D,fderiv_sub h₁ h₃,sub_apply,ext_sub,Pi.sub_apply,← h₂ i,← h₄ i]; rfl

lemma Grad.smul (h : Grad z p) (c : ℝ) : Grad (c • z) (fun i => c • p i) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  rw [ext_smul]
  refine ⟨h₁.const_smul c,fun i => ?_⟩
  rw [D,fderiv_const_smul h₁,smul_apply,ext_smul,Pi.smul_apply,← h₂ i]; rfl

lemma Grad.mul (h : Grad z p) (k : Grad w q) : Grad (z*w) (fun i => p i*w + z*q i) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  obtain ⟨h₃,h₄⟩ := k x hx
  rw [ext_mul]
  refine ⟨h₁.mul h₃,fun i => ?_⟩
  rw [ext_add,ext_mul,ext_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,← h₂ i,← h₄ i]
  exact UC.d_mul i h₁ h₃

lemma Regular.S (h : Regular P n z) : Regular P (n+1) (Folds.S P z) := by
  cases n with
  | zero =>
    let g := smoothRep z
    have hc (i : Fin N) : ContinuousOn (D g (standard i)) P.d.closed :=
      (show Continuous (D g (standard i)) from
        ((rep_smooth z).continuous_fderiv (by decide)).clm_apply continuous_const).continuousOn
    refine ⟨fun i => res P (hc i),fun y hy => ?_,fun _ => trivial⟩
    have he : extn (Folds.S P z) =ᶠ[𝓝 y] g := by
      filter_upwards [P.ok.isOpen.mem_nhds hy] with a ha
      exact extn_eq _ (subset_closure ha)
    refine ⟨((rep_smooth z).differentiable (by decide) y).congr_of_eventuallyEq he,fun i => ?_⟩
    rw [D,he.fderiv_eq,extn_eq _ (subset_closure hy)]
    rfl
  | succ k =>
    obtain ⟨g,_,he,_,hg⟩ := S_gain P k z h.bar
    exact .of_bar (hg.congr P.ok (fun y hy =>
      (extn_eq _ (subset_closure hy)).trans (he ⟨y,subset_closure hy⟩).symm))

end Corner.Up

