module
public import Resonant.Transversality.Residual
public import Resonant.Locality.Side

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


open Reduce Locality

lemma read_sol (B : Base N) (hf : Solves B.d h f) : Realizes B f (sample B f) :=
  read_sample B (classical_cont hf.2.1)

lemma solution (hf : Solves B.d h f) (hu : Realizes B f u) :
    equation (h^3) u (mean B) = 0 := by
  have hg : Smooth B.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  have h0 : B.d.perturb 0 = B.d := by simp [Data.perturb]
  exact to_eqn hg (h := h) (by rwa [h0]) hu

lemma onto_regular (hh : 0 < h) (hu : Realizes B f u) (ho : Function.Surjective (L (h^3) u)) :
    Regular B.d h f := by
  obtain ⟨hf,hi⟩ := L_fredholm (pow_pos hh 3) u
  exact Away.regular hh hu fun v he => (onto_inv hf hi ho).injective (he.trans (map_zero _).symm)

lemma fixed_regular (hf : Solves B.d h f) (hu : Realizes B f u)
    (ho : all 0 (h^3) U (mean B)) (hs : separated U u (mean B)) : Regular B.d h f := by
  have ha := ho 1 one_pos
  rw [zero_mul,zero_add] at ha
  apply onto_regular hf.1 hu
  intro v
  obtain ⟨⟨w,t⟩,hw⟩ := ha (pow_pos hf.1 3) u (solution hf hu) hs v
  rw [diff_apply,zero_mul,zero_add,zero_mul,zero_smul,add_zero] at hw
  exact ⟨w,hw⟩

lemma moving_onto (ho : all 1 0 U (mean B)) (hs : separated U u (mean B))
    (ha : 0 < a) (he : equation a u (mean B) = 0)
    (ht : L a u w + b • Folds.D u = 0) (hb : b ≠ 0) :
    Function.Surjective (L a u) := by
  have h := ho a ha
  rw [one_mul,add_zero] at h
  intro v
  obtain ⟨⟨r,t⟩,hr⟩ := h ha u he hs v
  rw [diff_apply,one_mul,add_zero,one_mul] at hr
  refine ⟨r - (t/b) • w,?_⟩
  rw [map_sub,map_smul,eq_neg_of_add_eq_zero_left ht,smul_neg,smul_smul,
    div_mul_cancel₀ _ hb,sub_neg_eq_add,hr]

lemma moving_regular {W : Family N} (ho : all 1 0 U (mean B))
    (hs : separated U (sample B (W t)) (mean B))
    (hf : ∀ᶠ r in 𝓝 t, Solves B.d (timeH h r) (W r))
    (hc : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 (Function.uncurry W) (t,x)) :
    Regular B.d (timeH h t) (W t) := by
  let V := fun r => sample B (W r)
  have hr := hf.self_of_nhds
  obtain ⟨w,hw,_⟩ := Crossing.strict_restrict (V := V) hc
    (hf.mono fun r h => read_sol B h)
  have he : (fun r => eqn ((timeH h r)^3) (V r) 0) =ᶠ[𝓝 t] fun _ => 0 :=
    hf.mono fun _ hs => solution hs (read_sol B hs)
  have hd : HasDerivAt (timeH h) (timeH h t) t := by
    simpa [timeH] using! (hasDerivAt_id' t).exp.const_mul h
  have h' := deriv_eqn (hd.pow 3) hw.hasDerivAt (hasDerivAt_const t (0 : X B))
  have hl := h'.unique ((hasDerivAt_const t (0 : X B)).congr_of_eventuallyEq he)
  simp only [mul_zero,map_zero,smul_zero,sub_zero] at hl
  apply onto_regular hr.1 (read_sol B hr)
  apply moving_onto ho hs (pow_pos hr.1 3) (solution hr (read_sol B hr)) hl
  have := hr.1
  positivity

lemma singular {d : Data N} (hi : SignedInertia d h f n 0) : Level d h f 0 := by
  have hc : Count d h f {0} 1 := by simpa using hi.2
  obtain ⟨l,e,he,_⟩ := hc.1
  obtain ⟨hl,hm⟩ := he 0
  exact ⟨e 0,(show l 0 = 0 from hl) ▸ hm⟩

end Corner.Transversality
