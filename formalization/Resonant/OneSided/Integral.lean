module
public import Resonant.OneSided.Probe

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


lemma weight (N : ℕ) (hh : 0 < h) (hs : h ≤ omega N / (2:ℝ)^N) :
    h^(2*N+3) ≤ h^2 * ((h^2/2)^N * omega N) := by
  rw [div_pow,← pow_mul]
  calc
    _ = h^2 * (h^(2*N) * h) := by rw [pow_add]; ring
    _ ≤ h^2 * (h^(2*N) * (omega N / (2:ℝ)^N)) := by gcongr
    _ = _ := by ring

lemma Patch.response (hp : Patch d D U r h φ) (hd : Geometry d)
    (hh : 0 < h) (hs : h ≤ omega N / (2:ℝ)^N)
    (hz : ContinuousOn (Z d U h) d.closed) (hf : ContinuousOn φ d.closed) :
    ∃ g, Probe d D r h g ∧ h^(2*N+3) ≤ Pairing d φ (Z d U h * g) := by
  obtain ⟨z,c,hc,hp⟩ := hp
  have hh₂ := pow_pos hh 2
  have hi : closedBall z (h^2) ⊆ d.Ω := fun x hx => (hp x hx).1.1
  let g := c • test (h^2) z
  have hg : Probe d D r h g := by
    refine ⟨⟨z,c,hc,rfl⟩,fun x hx => ?_⟩
    have hx' : x ∉ closedBall z (h^2) := fun a => hx.2 (hp x a).1.2
    simp [g,(test_outer hh₂ hx').1]
  refine ⟨g,hg,(weight N hh hs).trans ((mul_le_mul_of_nonneg_left (test_cube hd hh₂ hi)
    hh₂.le).trans ?_)⟩
  rw [cube,← integral_const_mul,Pairing]
  have ht : ContinuousOn (test (h^2) z) d.closed := (test_reg _ _).continuous.continuousOn
  apply setIntegral_mono_on
    ((continuousOn_const.mul (ht.pow 3)).integrableOn_compact hd.compact |>.mono_set subset_closure)
    ((hf.mul (hz.mul hg.smooth.continuous.continuousOn)).integrableOn_compact hd.compact
      |>.mono_set subset_closure) hd.isOpen.measurableSet
  intro x _
  by_cases hx : x ∈ closedBall z (h^2)
  · have hn := test_nonneg (h^2) z x
    have hl : test (h^2) z x ^ 3 ≤ test (h^2) z x :=
      pow_le_of_le_one hn (test_le ..) (by decide)
    exact (mul_le_mul_of_nonneg_left hl hh₂.le).trans
      ((mul_le_mul_of_nonneg_right (hp x hx).2 hn).trans_eq (by
        simp only [product,g,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring))
  simp [g,(test_outer hh₂ hx).1]

end Corner.OneSided
