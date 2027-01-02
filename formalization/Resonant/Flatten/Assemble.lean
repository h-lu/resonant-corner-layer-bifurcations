module
public import Resonant.Flatten.Boundary

/-! Glue local extensions at a finite cover. We also prove that the
normal derivative is independent of the chosen extension by approaching
a boundary point through the open domain. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {Ω : Set (E N)} {f g : Field N} {a : E N}

lemma extend_piece (h : ContDiffAt ℝ 2 g a) (hg : ∀ᶠ y in 𝓝 a, y ∈ Ω → g y = f y) :
    ∃ b : Field N, ContDiff ℝ 2 b ∧ ContDiff ℝ 2 (b * g) ∧ b =ᶠ[𝓝 a] 1 ∧
      ∀ y ∈ Ω, b y * g y = b y * f y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((h.eventually (by decide)).and hg)
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : ContDiff ℝ 2 (b : Field N) := b.contDiff
  have ht : tsupport (b : Field N) ⊆ ball a r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  refine ⟨b,hb,?_,b.eventuallyEq_one,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (b : Field N)
    · exact hb.contDiffAt.mul (hs (ht hy)).1
    · apply (show ContDiffAt ℝ 2 (0 : Field N) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · intro y hy
    by_cases hz : b y = 0
    · simp [hz]
    · rw [(hs (ht (subset_tsupport _ hz))).2 hy]

lemma glue (hc : IsCompact (closure Ω))
    (h : ∀ a ∈ closure Ω, ∃ g : Field N, ContDiffAt ℝ 2 g a ∧
      ∀ᶠ y in 𝓝 a, y ∈ Ω → g y = f y) :
    ∃ G : Field N, ContDiff ℝ 2 G ∧ EqOn G f Ω := by
  classical
  choose! g hg he using h
  choose! b hb hbg h1 hfg using fun x hx => extend_piece (hg x hx) (he x hx)
  let U := fun x => {y | b x y = 1}
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover U h1
  have all (t : Finset (E N)) (ht : ∀ x ∈ t, x ∈ closure Ω) :
      ∃ G : Field N, ContDiff ℝ 2 G ∧ ∀ y ∈ Ω, ∀ x ∈ t, y ∈ U x → G y = f y := by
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

lemma derivative_boundary (ho : IsOpen Ω) (ha : a ∈ closure Ω)
    (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a)
    (he : ∀ᶠ y in 𝓝 a, y ∈ Ω → f y = g y) : fderiv ℝ f a = fderiv ℝ g a := by
  have : NeBot (𝓝[Ω] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ω)))
    ((hg.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hm
  have hh : f =ᶠ[𝓝 y] g := by
    filter_upwards [hy,ho.mem_nhds hm] with z hz hz'
    exact hz hz'
  exact hh.fderiv_eq

end Corner.Flatten
