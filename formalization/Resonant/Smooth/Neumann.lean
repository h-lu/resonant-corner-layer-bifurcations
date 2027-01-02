module
public import Resonant.Smooth.Interior
public import Resonant.Smooth.Reflect

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


def LocalC2H (Ω : Set (E N)) (x : E N) (f : Field N) :=
  ∃ g : Field N, C2H x g ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → g y = f y

lemma neumann_half (hd : Geometry d) (u : Space hd) {V : Field N}
    (hv : ∀ x ∈ d.closed, Half x V) (hb : ∃ C, ∀ x ∈ d.Ω, ‖V x‖ ≤ C)
    (hu : ∀ w : Space hd, energyFormH1 (fun _ => 1) 0 V u w = 0) :
    ∃ g : Field N, ClassicalField d g ∧ Represents u (fieldJet g) ∧
      (∀ x ∈ d.Ω, Lap g x = V x * g x) ∧
      (∀ x ∈ d.closed, LocalC2H d.Ω x g) := by
  have hV : LocHalf hd.openSet V := fun x hx => hv x (subset_closure hx)
  obtain ⟨hi,hp,hg,hi'⟩ := half_interior (z := u) hd.nontrivialDim hV hb (fun w => hu w)
  have hc (x) (hx : x ∈ d.closed) :
      LocalC2H d.Ω x (precise u) := by
    by_cases ho : x ∈ d.Ω
    · exact ⟨_,hi' x ho,Eventually.of_forall fun _ _ => rfl⟩
    have hf : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hx,ho⟩
    obtain ⟨w,hw⟩ := hd.domain.2.2.2 x hf
    obtain ⟨g,hg,he,_⟩ := boundary_half (O := hd.openSet) hd.nontrivialDim hw (hv x hx) hu hi hp
    exact ⟨g,hg,he⟩
  obtain ⟨g,hs,he⟩ := glue (Ω := d.Ω) hd.compact
    (fun x hx => (hc x hx).imp fun _ h => ⟨h.1.smooth,h.2⟩)
  have he' (x) (hx : x ∈ d.Ω) := he.eventuallyEq_of_mem (hd.isOpen.mem_nhds hx)
  refine ⟨g,⟨fun _ _ => hs.contDiffAt,?_⟩,⟨(ae_precise u).trans ?_,hg.trans ?_⟩,?_,?_⟩
  · intro x hx w hw
    have hm := frontier_subset_closure hx
    obtain ⟨f,hf,hef,hn⟩ := boundary_half (O := hd.openSet) hd.nontrivialDim hw (hv x hm) hu hi hp
    refine Eq.trans (congrArg (fun L : E N →L[ℝ] ℝ => L w)
      (derivative_boundary hd.isOpen hm hs.contDiffAt hf.smooth ?_)) hn
    filter_upwards [hef] with y hy hy'
    exact (he hy').trans (hy hy').symm
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    exact (he hx).symm
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    change gradient (precise u) x = gradient g x
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left,inner_gradient_left,(he' x hx).fderiv_eq]
  · intro x hx
    rw [Lap,(InnerProductSpace.laplacian_congr_nhds (he' x hx)).eq_of_nhds,he hx]
    exact hp x hx
  · intro x hx
    obtain ⟨f,hf,hef⟩ := hc x hx
    exact ⟨f,hf,hef.mono fun y hy hy' => (hy hy').trans (he hy').symm⟩

lemma LocalC2H.sub_const (hf : LocalC2H Ω x f) (c : ℝ) :
    LocalC2H Ω x (f - (fun _ => c)) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨g - (fun _ => c),⟨hg.smooth.sub contDiffAt_const,fun v w => ?_⟩,
    he.mono fun _ h h' => congrArg (· - c) (h h')⟩
  have hh : fderiv ℝ (g - (fun _ => c)) =ᶠ[𝓝 x] fderiv ℝ g := by
    filter_upwards [hg.smooth.eventually (by decide)] with y hy
    rw [fderiv_sub (hy.differentiableAt (by decide)) (differentiableAt_const _),
      fderiv_const_apply,sub_zero]
  exact (hg.entries v w).congr ((hh.fderiv (𝕜 := ℝ)).mono fun y h =>
    congrArg (fun L : E N →L[ℝ] E N →L[ℝ] ℝ => L v w) h)

end Corner.Up

