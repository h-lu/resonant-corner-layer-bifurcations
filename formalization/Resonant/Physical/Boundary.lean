module
public import Resonant.Flatten.Assemble
public import Resonant.Physical.Ordered

/-! Recover a classical solution to the genuine Neumann equation from
the weak one. Values and gradients agree almost everywhere. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TauCeti TauCeti.PDE Elliptic
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l : ℝ} {c : Line}
  {s : Setup d U h b c} {v : Space s.geom}
open Flatten

lemma classical_neumann (hd : Geometry d) (u : Space hd) {V : Field N}
    (hv : ∀ x ∈ d.closed, ContDiffAt ℝ 1 V x) (hb : ∃ C, ∀ x ∈ d.Ω, ‖V x‖ ≤ C)
    (hu : ∀ w : Space hd, energyFormH1 (fun _ => 1) 0 V u w = 0) :
    ∃ g : Field N, ClassicalField d g ∧ Represents u (fieldJet g) ∧
      ∀ x ∈ d.Ω, Lap g x = V x * g x := by
  have hV : ContDiffOn ℝ 1 V d.Ω := fun x hx => (hv x (subset_closure hx)).contDiffWithinAt
  obtain ⟨hi,hp,hg⟩ := interior_classical (u := u) hd.nontrivialDim hV hb (fun w => hu w)
  have hc (x) (hx : x ∈ d.closed) :
      ∃ g : Field N, ContDiffAt ℝ 2 g x ∧ ∀ᶠ y in 𝓝 x, y ∈ d.Ω → g y = precise u y := by
    by_cases ho : x ∈ d.Ω
    · exact ⟨_,hi.contDiffAt (hd.isOpen.mem_nhds ho),Eventually.of_forall fun _ _ => rfl⟩
    have hf : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hx,ho⟩
    obtain ⟨w,hw⟩ := hd.domain.2.2.2 x hf
    obtain ⟨g,hg,he,_⟩ := boundary_extension (O := hd.openSet) hd.nontrivialDim hw (hv x hx) hu hi hp
    exact ⟨g,hg,he⟩
  obtain ⟨g,hs,he⟩ := glue (Ω := d.Ω) hd.compact hc
  have he' (x) (hx : x ∈ d.Ω) := he.eventuallyEq_of_mem (hd.isOpen.mem_nhds hx)
  refine ⟨g,⟨fun _ _ => hs.contDiffAt,?_⟩,⟨(ae_precise u).trans ?_,hg.trans ?_⟩,?_⟩
  · intro x hx w hw
    have hm := frontier_subset_closure hx
    obtain ⟨f,hf,hef,hn⟩ := boundary_extension (O := hd.openSet) hd.nontrivialDim hw (hv x hm) hu hi hp
    refine Eq.trans (congrArg (fun L : E N →L[ℝ] ℝ => L w)
      (derivative_boundary hd.isOpen hm hs.contDiffAt hf ?_)) hn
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

lemma Setup.Eigen.realization (he : s.Eigen l v) (hn : ⟪s.K v,s.K v⟫ = 1) :
    ∃ g : Field N, WMode d U b c h l g ∧ Represents v (fieldJet g) := by
  obtain ⟨g,hg,hv,hp⟩ := classical_neumann s.geom v
    (fun x hx => (s.potential_c2 l x hx).of_le (by decide)) (s.potential_bdd l) he.neumann
  exact ⟨g,⟨hg,(s.K_mass hv hv).symm.trans hn,fun x hx => s.point_equation l g x hx (hp x hx)⟩,hv⟩

lemma Setup.reverse (s : Setup d U h b c) (l : ℝ) (f : PhysicalJet N) (hw : WeakMode d U b c h l f) :
    ∃ g, WMode d U b c h l g ∧ f.same d (fieldJet g) := by
  obtain ⟨v,hv⟩ := represent s.geom hw.1
  obtain ⟨hn,he⟩ := (s.weak_iff hv).mp hw
  obtain ⟨g,hg,h⟩ := he.realization hn
  exact ⟨g,hg,hv.1.symm.trans h.1,hv.2.symm.trans h.2⟩

lemma Expansion.realize (A : Expansion s) :
    ∃ e : ℕ → Field N, (∀ i, WMode d U b c h (A.val i) (e i)) ∧
      ∀ i, Represents (A.vec i) (fieldJet (e i)) := by
  choose g hg hv using fun i => (A.eig i).realization ((s.weak_iff (rep _)).mp (A.weak i)).1
  exact ⟨g,hg,hv⟩

end Corner.Physical
