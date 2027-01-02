module
public import Resonant.Rotary.Action
public import Resonant.Cluster.Gap

@[expose] public noncomputable section
namespace Corner.FibreAction
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}

structure Motion (B : Base N) where
  g : E N ≃ₗᵢ[ℝ] E N
  inside : ∀ x, g x ∈ B.d.Ω ↔ x ∈ B.d.Ω

namespace Motion
variable (G : Motion B)

def inv : Motion B := ⟨G.g.symm,fun x => by
  rw [← G.inside (G.g.symm x),G.g.apply_symm_apply]⟩

lemma closed : MapsTo G.g B.d.closed B.d.closed :=
  MapsTo.closure (fun x => (G.inside x).mpr) G.g.continuous

def act : C(↥B.d.closed,↥B.d.closed) :=
  ⟨fun x => ⟨G.g x,G.closed x.2⟩,(G.g.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pull : X B →L[ℝ] X B := ContinuousMap.compCLM ℝ ℝ G.act

lemma apply (u : X B) (x : B.d.closed) : G.pull u x = u (G.act x) := rfl

lemma mul (u v : X B) : G.pull (u*v) = G.pull u * G.pull v := rfl

lemma one : G.pull 1 = 1 := rfl

lemma stable (G : Motion B) (u v : X B) : pair B (G.pull u) (G.pull v) = pair B u v := by
  have hm := G.g.measurePreserving.restrict_preimage B.ok.isOpen.measurableSet
  have he : G.g ⁻¹' B.d.Ω = B.d.Ω := Set.ext G.inside
  rw [he] at hm
  rw [pair_field,pair_field,Pairing,Pairing,
    ← hm.integral_comp G.g.toHomeomorph.measurableEmbedding (fun x => extn u x * extn v x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
  rw [extn_eq _ (subset_closure hx),extn_eq _ (subset_closure hx),
    extn_eq _ (G.closed (subset_closure hx)),extn_eq _ (G.closed (subset_closure hx))]
  rfl

lemma outward (hy : Outward B.d.Ω x y) : Outward B.d.Ω (G.g x) (G.g y) := by
  obtain ⟨p,hp,hz,hn,hs,rfl⟩ := hy
  have he := (Rotary.gradient_map G.g.symm p (G.g x))
  rw [G.g.symm_apply_apply,LinearIsometryEquiv.symm_symm] at he
  refine ⟨p ∘ G.g.symm,?_,?_,?_,?_,?_⟩
  · exact (show ContDiffAt ℝ ∞ p (G.g.symm (G.g x)) by simpa).comp _ G.g.symm.contDiff.contDiffAt
  · simpa
  · rw [he]; exact (map_ne_zero_iff G.g G.g.injective).mpr hn
  · have hc := G.g.symm.continuous.tendsto (G.g x)
    rw [G.g.symm_apply_apply] at hc
    filter_upwards [hc.eventually hs] with z h
    exact (G.inv.inside z).symm.trans h
  rw [map_smul,he,G.g.norm_map]

lemma classical (hf : ClassicalField B.d f) : ClassicalField B.d (f ∘ G.g) := by
  refine ⟨fun x hx => (hf.1 _ (G.closed hx)).comp _ G.g.contDiff.contDiffAt,?_⟩
  intro x hx e he
  rw [← inner_gradient_left,Rotary.gradient_map,← G.g.inner_map_map,
    G.g.apply_symm_apply,inner_gradient_left]
  apply hf.2 _ _ _ (G.outward he)
  rw [frontier] at hx ⊢
  exact ⟨G.closed hx.1,by simpa [B.ok.isOpen.interior_eq,G.inside] using hx.2⟩

end Motion

end Corner.FibreAction
