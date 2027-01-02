module
public import Resonant.Flatten.Reflected

/-! Testing a bounded divergence equation against smooth compact
functions is sufficient, using continuity on the full Sobolev space. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open TauCeti.PDE
variable {O : Opens (E N)} {A : Elliptic.Coeff N} {V : Field N}

def term (T : E N → Form N) (V f : Field N) (g : E N → E N) (φ : Field N) (x : E N) :=
  T x (gradient φ x) (g x) + V x * f x * φ x

lemma term_test (h : Elliptic.Bounds O A V) (u : W O)
    {f : Field N} {g : E N → E N} (hf : ⇑(W1p.value u) =ᵐ[volume.restrict (O : Set (E N))] f)
    (hg : ⇑(W1p.gradient u) =ᵐ[volume.restrict (O : Set (E N))] g) (φ : 𝓓(O,ℝ)) :
    IntegrableOn (term (op A) V f g φ) (O : Set (E N)) ∧
    energyFormH1 A 0 V u (W1p.ofTestFunctionₗ volume O 2 φ) =
      ∫ x in (O : Set (E N)), term (op A) V f g φ x := by
  let v := W1p.ofTestFunctionₗ volume O 2 φ
  obtain ⟨hi,hE⟩ := energy_test h u φ
  have hj := h.int_lower u v
  have he : (fun x => op A x (gradTest φ x) (W1p.gradient u x) + V x * W1p.value u x * W1p.value v x)
      =ᵐ[volume.restrict (O : Set (E N))] term (op A) V f g φ := by
    filter_upwards [hf,hg,W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x ha hb hc
    rw [ha,hb,show W1p.value v x = φ x from hc]
    rfl
  refine ⟨(hi.add hj).congr he,?_⟩
  rw [h.split,hE]
  exact (integral_add hi hj).symm.trans (integral_congr_ae he)

lemma equation_of_test (h : Elliptic.Bounds O A V) (u : W O)
    (hh : ∀ φ : 𝓓(O,ℝ), energyFormH1 A 0 V u (W1p.ofTestFunctionₗ volume O 2 φ) = 0) :
    Equation A V u := by
  intro v
  let L := energyFormH1L (a := A) (b := 0) (c := V) h.integrand u
  have hs : IsClosed {w | L w = 0} := isClosed_eq L.continuous continuous_const
  have hh' (φ : 𝓓(O,ℝ)) : L (W1p.ofTestFunctionₗ volume O 2 φ) = 0 :=
    (energyFormH1L_apply _ _ _).trans (hh φ)
  exact (energyFormH1L_apply h.integrand u v).symm.trans
    (w1p0Submodule_subset_of_isClosed hs hh' v.property)

end Corner.Flatten
