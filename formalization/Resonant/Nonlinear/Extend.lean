module
public import Resonant.Nonlinear.Measurable

/-! Extension of a finite-order representative from the domain
to a neighborhood of the closure. -/
public noncomputable section
namespace Corner.Nonlinear
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {Ω : Set (E N)} {f g : Field N} {a : E N}

variable {k : ℕ}

lemma extend_piece (h : ContDiffAt ℝ k g a) (hg : ∀ᶠ y in 𝓝 a, y ∈ Ω → g y = f y) :
    ∃ b : Field N, ContDiff ℝ k b ∧ ContDiff ℝ k (b * g) ∧ b =ᶠ[𝓝 a] 1 ∧
      ∀ y ∈ Ω, b y * g y = b y * f y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((h.eventually (by simp)).and hg)
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : ContDiff ℝ k (b : Field N) := b.contDiff
  have ht : tsupport (b : Field N) ⊆ ball a r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  refine ⟨b,hb,?_,b.eventuallyEq_one,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (b : Field N)
    · exact hb.contDiffAt.mul (hs (ht hy)).1
    · apply (show ContDiffAt ℝ k (0 : Field N) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · intro y hy
    by_cases hz : b y = 0
    · simp [hz]
    · rw [(hs (ht (subset_tsupport _ hz))).2 hy]

lemma glue (hc : IsCompact (closure Ω))
    (h : ∀ a ∈ closure Ω, ∃ g : Field N, ContDiffAt ℝ k g a ∧
      ∀ᶠ y in 𝓝 a, y ∈ Ω → g y = f y) :
    ∃ G : Field N, ContDiff ℝ k G ∧ EqOn G f Ω := by
  classical
  choose! g hg he using h
  choose! b hb hbg h1 hfg using fun x hx => extend_piece (hg x hx) (he x hx)
  let U := fun x => {y | b x y = 1}
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover U h1
  have all (t : Finset (E N)) (ht : ∀ x ∈ t, x ∈ closure Ω) :
      ∃ G : Field N, ContDiff ℝ k G ∧ ∀ y ∈ Ω, ∀ x ∈ t, y ∈ U x → G y = f y := by
    induction t using Finset.induction with
    | empty => exact ⟨0,contDiff_const,by simp⟩
    | @insert a t ha ih =>
      have ha' := ht a (Finset.mem_insert_self ..)
      obtain ⟨G,hG,h⟩ := ih fun _ hx => ht _ (Finset.mem_insert_of_mem hx)
      refine ⟨b a * g a + (1 - b a) * G,
        (hbg a ha').add ((contDiff_const.sub (hb a ha')).mul hG),?_⟩
      intro y hy x hx hxy
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,hfg a ha' y hy]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [show b _ y = 1 from hxy,one_mul,sub_self,zero_mul,add_zero]
      · rw [h y hy x hx hxy]
        ring
  obtain ⟨G,hG,h⟩ := all s hs
  refine ⟨G,hG,fun y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hcov (subset_closure hy))
  exact h y hy x hx hxy


open TauCeti.PDE Physical
variable {d : Data N} {V : Field N}

lemma global_first (hd : Geometry d) (u : Space hd)
    (hm : Measurable V) (h : ∃ C, ∀ x, ‖V x‖ ≤ C)
    (hu : ∀ w : Space hd, energyFormH1 (fun _ => 1) 0 V u w = 0) :
    ∃ g : Field N, ContDiff ℝ 1 g ∧ ⇑(J hd u) =ᵐ[volume.restrict d.Ω] g := by
  have hb : Elliptic.Bounds hd.openSet (fun _ => 1) V :=
    ⟨⟨1,1,uniformlyEllipticOn_const_one_one _⟩,aestronglyMeasurable_const,
      hm.aestronglyMeasurable,⟨_,fun x _ => h.choose_spec x⟩,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩⟩
  have hc := first (z := u) hd.nontrivialDim hb (fun v => hu v)
  have hg (x) (hx : x ∈ d.closed) :
      ∃ g : Field N, ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, y ∈ d.Ω → g y = precise u y := by
    by_cases ho : x ∈ d.Ω
    · exact ⟨_,hc.contDiffAt (hd.isOpen.mem_nhds ho),Eventually.of_forall fun _ _ => rfl⟩
    have hf : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hx,ho⟩
    obtain ⟨w,hw⟩ := hd.domain.2.2.2 x hf
    exact extension (O := hd.openSet) hd.nontrivialDim hw hm h hu hc.continuousOn
  obtain ⟨g,hs,he⟩ := glue (k := 1) (Ω := d.Ω) hd.compact hg
  refine ⟨g,hs,?_⟩
  rw [J_val]
  refine (ae_precise u).trans ?_
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  exact (he hx).symm

end Corner.Nonlinear
