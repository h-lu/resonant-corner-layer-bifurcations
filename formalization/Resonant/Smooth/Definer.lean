module
public import Resonant.Smooth.Seeley

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


/-- Local defining function with a fixed transverse direction. It
is affine along that direction on all lines. -/
structure Definer (d : Data N) (a e : E N) (q : Field N) : Prop where
  zero : q a = 0
  smooth : ContDiffAt ℝ ∞ q a
  line : ∀ y : E N, ∀ t : ℝ, q (y + t • e) = q y - t
  side : ∀ᶠ y in 𝓝 a, y ∈ d.Ω ↔ q y < 0

lemma definer (hd : Geometry d) (ha : a ∈ frontier d.Ω) : ∃ e q, Definer d a e q := by
  obtain ⟨v,hv⟩ := hd.domain.2.2.2 a ha
  obtain ⟨A,φ,hA,_,h₀,hφ,_,hs⟩ := defining_graph (identify hd.nontrivialDim) hv
  let m := N-1
  let R := A.linearIsometryEquiv
  let e := R.symm (axis m)
  let q : Field N := fun y => φ (horizontal m (A y)) - vertical m (A y)
  have hA' (y) : A y = R (y-a) := by
    have h := A.map_vsub y a
    simpa [R,hA] using h.symm
  have hc : ContDiff ℝ ∞ A := by
    rw [show (A : E N → Model m) = fun y => R (y-a) from funext hA']
    exact R.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨e,q,by simp [q,hA,h₀],?_,?_,?_⟩
  · have h : ContDiffAt ℝ ∞ φ (horizontal m (A a)) := by simpa [hA] using hφ
    exact (h.comp a ((horizontal m).contDiff.contDiffAt.comp a hc.contDiffAt)).sub
      ((vertical m).contDiff.contDiffAt.comp a hc.contDiffAt)
  · intro y t
    have hh : A (y+t • e) = A y + t • axis m := by
      have ht : R e = axis m := R.apply_symm_apply _
      rw [hA',hA' y,add_sub_right_comm,map_add,map_smul,ht]
    unfold q
    rw [hh,map_add,map_smul,map_add,map_smul]
    simp
    ring
  · have ht : Tendsto A (𝓝 a) (𝓝 0) := hA ▸ A.continuous.tendsto a
    filter_upwards [ht.eventually hs] with y hy
    simpa [q,sub_neg] using hy

namespace Definer
variable {q : Field N}

lemma transv (h : Definer d a e q) (hq : DifferentiableAt ℝ q x) :
    fderiv ℝ q x e = -1 := by
  have hp : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have hh : DifferentiableAt ℝ q (x + (0:ℝ) • e) := by simpa
  have ht := hh.hasFDerivAt.comp_hasDerivAt 0 hp
  have he : q ∘ (fun t : ℝ => x+t • e) = fun t => q x - t := funext (h.line x)
  rw [he] at ht
  simpa using ht.unique ((hasDerivAt_const (0:ℝ) (q x)).sub (hasDerivAt_id' (0:ℝ)))

lemma front (h : Definer d a e q) (hd : Geometry d) :
    ∀ᶠ y in 𝓝 a, y + q y • e ∈ frontier d.Ω := by
  have ht : Tendsto (fun y => y + q y • e) (𝓝 a) (𝓝 a) := by
    simpa [h.zero] using! (continuousAt_id.add
      (h.smooth.continuousAt.smul (continuousAt_const (y := e)))).tendsto
  have h₁ : ContDiffAt ℝ 1 q a := h.smooth.of_le (by simp)
  filter_upwards [ht.eventually (h₁.eventually (by decide)),ht.eventually h.side.eventually_nhds]
    with y hy hs
  have h₂ := hy.differentiableAt (by decide)
  refine defining_frontier hd h₂ (by rw [h.line,sub_self]) ?_ hs
  intro hz
  have h₃ := h.transv h₂
  rw [← inner_gradient_left,hz,inner_zero_left] at h₃
  norm_num at h₃

end Definer

end Corner.Up

