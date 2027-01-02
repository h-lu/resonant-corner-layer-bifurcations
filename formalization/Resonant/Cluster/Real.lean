module
public import Resonant.Cluster.Band
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
lemma mass_right (β : Weight B) (u v : X B) : pair B u (β.density*v) = β.mass u v := by
  rw [β.mass_left,pair_mul]

lemma Spectrum.weighted (A : Spectrum β U h) (hv : Acts h A.base v (β.density*p))
    (i : ℕ) : A.coeff i p = A.val i * A.coeff i v := by
  rw [← A.diagonal hv,mass_right]; rfl

lemma Spectrum.eigen (A : Spectrum β U h) (hm : WMode B.d U β.field c h μ f)
    (hf : Realizes B f v) : Acts h A.base v (β.density*(μ • v)) := by
  refine Acts.of_classical A.setup.pos hm.1 A.base_eq hf ?_
  intro x hx
  have he := hm.2.2 x hx
  rw [Tphys] at he
  rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,Weight.den,smul_eq_mul,← hf]
  have hp := β.pos x x.2
  field_simp
  exact (mul_comm ..).trans he

lemma Spans.eigen (e : Spans A I T) (hi : μ ∈ I) (hm : WMode B.d U β.field c h μ f)
    (hf : Realizes B f v) : T (get β k T v) = v := by
  apply e.complete
  intro i hh
  have he := A.weighted (A.eigen hm hf) i
  rw [map_smul,smul_eq_mul] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by rintro rfl; contradiction)

def put (T : Frame B k) (s : ℝ) := s⁻¹ • T
def take (β : Weight B) (T : Frame B k) (s : ℝ) := s • get β k T

lemma duality (hs : s ≠ 0) (ho : Ortho β T) (ξ : E k) :
    take β T s (put T s ξ) = ξ := by
  simp only [take,put,smul_apply,map_smul,inv_smul_smul₀ hs]
  exact ho ξ

lemma projected (β : Weight B) (T : Frame B k) (hs : s ≠ 0) (u : X B) :
    put T s (take β T s u) = T (get β k T u) := by
  simp only [take,put,smul_apply,map_smul,smul_inv_smul₀ hs]

variable {e : Fin k → Field N}

lemma synth_rep (he : ∀ i, Realizes B (e i) (T (axis i))) (ξ : E k) :
    Realizes B (synth e ξ) (T ξ) := by
  intro x
  rw [cols T ξ,ContinuousMap.sum_apply]
  simp only [synth,ContinuousMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (ξ i * ·) (he i x)

lemma coeffs_rep (hc : s^2 = c h) (hs : s ≠ 0)
    (he : ∀ i, Realizes B (e i) (put T s (axis i))) (hf : Realizes B f u) :
    coeffs B.d β.field c h e f = take β T s u := by
  ext i
  change weighted B.d β.field c h (e i) f = s * get β k T u i
  rw [weight_eq,← β.represented (he i) hf,put,smul_apply,map_smul,
    smul_apply,smul_eq_mul,get_apply,← hc,sq]
  field_simp

lemma Spans.frame (H : Spans A I T) (hc : s^2 = c h) (hs : s ≠ 0)
    (hw : WCount B.d U β.field c h I k)
    (hreg : ∀ i, ClassicalField B.d (e i)) (he : ∀ i, Realizes B (e i) (put T s (axis i))) :
    WFrame B.d U β.field c h I e := by
  refine ⟨hw,hreg,fun i j => ?_,fun l hl f hm => ?_⟩
  · change (coeffs B.d β.field c h e (e j)) i = _
    rw [coeffs_rep hc hs he (he j),duality hs H.ortho]
    simp [axis]
  · let v := res B (classical_cont hm.1)
    have hv : Realizes B f v := fun _ => rfl
    rw [coeffs_rep (β := β) hc hs he hv]
    apply (synth_rep he _).eq
    rw [projected β T hs,H.eigen hl hm hv]
    exact hv


end Corner.Cluster
