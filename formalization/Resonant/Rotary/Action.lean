module
public import Resonant.Rotation.Equation
public import Resonant.ShellPerturb.Rotate

@[expose] public noncomputable section
namespace Corner.Rotary
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}

def Action {k j : ℕ} (g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)) :=
  ∀ x, quotient (k+1) j (g x) = quotient (k+1) j x

lemma transitive (hx : quotient (k+1) j x = quotient (k+1) j y) :
    ∃ g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j), Action (k := k) (j := j) g ∧ g x = y := by
  have he : ‖x‖ = ‖y‖ := by rw [← Rotation.norm x,hx,Rotation.norm]
  have hf : (Rotation.big k j).fst (x-y) = 0 := by
    rw [map_sub,← Rotation.front x,hx,Rotation.front,sub_self]
  let g := (Submodule.span ℝ ({x-y} : Set (E (k+1+j))))ᗮ.reflection
  refine ⟨g,?_,Submodule.reflection_sub he⟩
  intro z
  have ha : (Rotation.big k j).fst (g z) = (Rotation.big k j).fst z := by
    rw [show g z = _ from Submodule.reflection_orthogonal_apply _ z,
      Submodule.reflection_singleton_apply,map_neg,map_sub,map_nsmul,map_smul,hf]
    simp
  apply Rotation.ext
  · rw [Rotation.front,Rotation.front,ha]
  have ht := (Rotation.big k j).norm_sq (g z)
  rw [g.norm_map,ha] at ht
  rw [Rotation.height,Rotation.height]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (add_left_cancel (ht.symm.trans ((Rotation.big k j).norm_sq z)))

lemma gradient_map (g : E n ≃ₗᵢ[ℝ] E n) (f : Field n) (a : E n) :
    gradient (f ∘ g) a = g.symm (gradient f (g a)) := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,← g.inner_map_map (g.symm _) _,g.apply_symm_apply,inner_gradient_left]
  change fderiv ℝ (f ∘ g.toContinuousLinearEquiv) a b = _
  rw [g.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

lemma outward_map (hg : Action (k := k) (j := j) g) (r : ℝ)
    (ho : Outward (rotated d j r).Ω (g x) y) :
    Outward (rotated d j r).Ω x (g.symm y) := by
  obtain ⟨f,hf,hz,hn,hs,rfl⟩ := ho
  refine ⟨f ∘ g,hf.comp x g.contDiff.contDiffAt,hz,?_,?_,?_⟩
  · rw [gradient_map]
    exact (map_ne_zero_iff g.symm g.symm.injective).mpr hn
  · filter_upwards [(g.continuous.tendsto x).eventually hs] with z ht
    change quotient (k+1) j (g z) ∈ d.Ω ↔ _ at ht
    rw [hg z] at ht
    exact ht
  rw [map_smul,gradient_map,g.symm.norm_map]

lemma Action.closed (hg : Action (k := k) (j := j) g) (hp : HalfSpace d)
    (hx : x ∈ (rotated d j r).closed) : g x ∈ (rotated d j r).closed := by
  rwa [Rotation.closed hp,mem_preimage,hg x,← mem_preimage,← Rotation.closed hp j r]

lemma Action.solves (hg : Action (k := k) (j := j) g) (hd : Geometry d)
    (hp : HalfSpace d) (hu : Solves (rotated d j r) h u) :
    Solves (rotated d j r) h (u ∘ g) := by
  refine ⟨hu.1,⟨fun x hx => (hu.2.1.1 _ (hg.closed hp hx)).comp x g.contDiff.contDiffAt,?_⟩,?_⟩
  · intro x hx y hy
    have hb : g x ∈ frontier (rotated d j r).Ω := by
      rw [Rotation.boundary hd hp,mem_preimage,hg x]
      rwa [Rotation.boundary hd hp] at hx
    obtain ⟨z,hz⟩ := hd.domain.2.2.2 _ (show quotient (k+1) j (g x) ∈ frontier d.Ω by
      rwa [Rotation.boundary hd hp] at hb)
    have ho := Rotation.outward (hp _ (frontier_subset_closure
      (show quotient (k+1) j (g x) ∈ frontier d.Ω by rwa [Rotation.boundary hd hp] at hb))) hz r
    apply Rotation.same_zero (outward_map hg r ho) hy
    rw [← inner_gradient_left,gradient_map,g.symm.inner_map_map,inner_gradient_left]
    exact hu.2.1.2 _ hb _ ho
  intro x hx
  have hx' : g x ∈ (rotated d j r).Ω := by
    change quotient (k+1) j (g x) ∈ d.Ω
    rw [hg x]
    exact hx
  have he := hu.2.2 (g x) hx'
  simp only [F,rotated,Function.comp_apply,ShellPerturb.lap_comp g u,hg x] at he ⊢
  exact he

end Corner.Rotary
