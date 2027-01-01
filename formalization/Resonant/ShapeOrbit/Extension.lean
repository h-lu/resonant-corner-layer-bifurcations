module
public import Resonant.ShapeSelect.Leading

@[expose] public noncomputable section
namespace Corner.ShapeOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Profile Sector Growing joint)
open ShapePulse (Light Pulse)
open ShapeAmp
open Orbit (Param action)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A E : Plane → Wave} {α β : ℂ} {f g w u : Wave} {d : Plane → ℂ}

lemma extend (hf : Pulse I F) (ho : IsOpen I) (hr : ρ ∈ I) :
    ∃ G, Pulse univ G ∧ ∀ᶠ s in 𝓝 ρ, ∀ x, G (s,x) = F (s,x) := by
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hr)
  let b : ContDiffBump ρ := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let G : Profile := fun p z => b p.1 * F p z
  let J := {s : ℝ | δ/2 < dist s ρ}
  have hJ : IsOpen J := isOpen_lt continuous_const (by fun_prop)
  have ha (s : ℝ) (hs : s ∉ I) : s ∈ J := by
    have hu : δ ≤ dist s ρ := not_lt.mp fun h => hs (hg h)
    exact lt_of_lt_of_le (half_lt_self hδ) hu
  have he (p : Plane) (hp : p.1 ∈ J) : G p = 0 := by
    funext z
    unfold G
    rw [b.zero_of_le_dist (x := p.1) (le_of_lt hp),zero_mul]
    rfl
  have hi : Pulse I G :=
    hf.scale (X := fun r _ => b r) (fun _ _ => ⟨fun _ => rfl,fun _ =>
      b.contDiff.contDiffAt.comp _ contDiffAt_fst⟩) ho
  have hj (m : ℤ) : Growing J m G :=
    (Growing.zero J m).congr hJ fun p hp => congrFun (he p hp.1)
  refine ⟨G,⟨fun m => ⟨?_,?_⟩⟩,?_⟩
  · intro σ hσ
    apply NormalODE.Symbol.localize
    intro p _
    by_cases hp : p.1 ∈ I
    · exact ⟨_,ShapeODE.opened ho,⟨hp,trivial⟩,(hi.sym m).both _ hσ⟩
    exact ⟨_,ShapeODE.opened hJ,⟨ha _ hp,trivial⟩,(hj m).both _ hσ⟩
  · intro s _ x
    by_cases hs : s ∈ I
    · exact (hi.sym m).periodic s hs x
    exact (hj m).periodic s (ha _ hs) x
  filter_upwards [b.eventuallyEq_one] with s hs x
  funext z
  unfold G
  rw [show b s = 1 from hs,one_mul]

lemma smooth (hf : Pulse univ F) : ContDiff ℝ ∞ (joint F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  exact ((hf.sym 0).both.reg (q.1,q.2.2) ⟨trivial,trivial⟩ q.2.1).comp
    (f := fun r : ShapeODE.Point => ((r.1,r.2.2),r.2.1)) q (by fun_prop)

end Corner.ShapeOrbit
