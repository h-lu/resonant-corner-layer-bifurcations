module
public import Resonant.Smooth.Bar

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}

lemma extend_half (h : Half a g) (hg : ∀ᶠ y in 𝓝 a, y ∈ Ω → g y = f y) :
    ∃ b : Field N, ContDiff ℝ 2 b ∧ (∀ y, Half y (b * g)) ∧ b =ᶠ[𝓝 a] 1 ∧
      ∀ y ∈ Ω, b y * g y = b y * f y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.eventually.and hg)
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : ContDiff ℝ 2 (b : Field N) := b.contDiff
  have ht : tsupport (b : Field N) ⊆ ball a r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  refine ⟨b,hb,?_,b.eventuallyEq_one,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport (b : Field N)
    · exact (Half.of_c1 ((hb.contDiffAt).of_le (by decide))).mul (hs (ht hy)).1
    · apply (Half.const (0:ℝ)).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · intro y hy
    by_cases hz : b y = 0
    · simp [hz]
    · rw [(hs (ht (subset_tsupport _ hz))).2 hy]

lemma glue_half (hc : IsCompact (closure Ω))
    (h : ∀ a ∈ closure Ω, AtB Ω a 0 f) :
    ∃ G : Field N, (∀ y, Half y G) ∧ EqOn G f Ω := by
  classical
  simp only [AtB] at h
  choose! g hg he using h
  choose! b hb hbg h1 hfg using fun x hx => extend_half (hg x hx) (he x hx)
  let U := fun x => {y | b x y = 1}
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover U h1
  have all (t : Finset (E N)) (ht : ∀ x ∈ t, x ∈ closure Ω) :
      ∃ G : Field N, (∀ y, Half y G) ∧ ∀ y ∈ Ω, ∀ x ∈ t, y ∈ U x → G y = f y := by
    induction t using Finset.induction with
    | empty => exact ⟨0,fun _ => Half.const _,by simp⟩
    | @insert a t ha ih =>
      have ha' := ht a (Finset.mem_insert_self ..)
      obtain ⟨G,hG,h⟩ := ih fun _ hx => ht _ (Finset.mem_insert_of_mem hx)
      refine ⟨b a * g a + (1 - b a) * G,
        fun y => (hbg a ha' y).add (((Half.const (1:ℝ)).sub
          (Half.of_c1 ((hb a ha').contDiffAt.of_le (by decide)))).mul (hG y)),?_⟩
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


lemma Bar.extension (hd : Geometry d) (h : Bar d n f) :
    ∃ g, (∀ y, Half y g) ∧ EqOn g f d.Ω :=
  glue_half hd.compact fun x hx => (h x hx).mono (Nat.zero_le n)

lemma LocalC2H.atB (ho : IsOpen Ω) (h : LocalC2H Ω x f) : AtB Ω x 2 f := by
  obtain ⟨g,hg,he⟩ := h
  refine AtB.congr (f := g) ?_ ho (he.mono fun _ ha hy => (ha hy).symm)
  have h₁ : AtB Ω x 1 g := AtB.from_c (by simpa using hg.smooth)
  rw [AtB]
  refine ⟨h₁,h₁.diff,fun i => ?_⟩
  have hv := D_smooth hg.smooth (standard i)
  rw [AtB]
  refine ⟨AtB.of_half (Half.of_c1 hv),(hv.eventually (by decide)).mono
    fun _ h _ => h.differentiableAt (by decide),fun j => ?_⟩
  apply AtB.of_half
  refine (hg.entries (standard j) (standard i)).congr ?_
  filter_upwards [hg.smooth.eventually (by decide)] with y hy
  exact D_deriv hy _ _

lemma S_base (P : Base N) (z : X P) (hf : Bar P.d 0 f)
    (hfe : ∀ x ∈ P.d.Ω, f x = extn z x) :
    ∃ g, ClassicalField P.d g ∧ (∀ x : P.d.closed, g x = S P z x) ∧
      (∀ x : P.d.closed, g x - Lap g x = z x) ∧ Bar P.d 2 g := by
  obtain ⟨b,hb,he⟩ := hf.extension P.ok
  have h : EqOn b (extn z) P.d.Ω := fun x hx => (he hx).trans (hfe x hx)
  have hp := eq_closed P.ok (fun x _ => (hb x).continuous.continuousWithinAt)
    (extn_cont z) ((ae_restrict_mem P.ok.isOpen.measurableSet).mono fun _ hx => h hx)
  obtain ⟨g,hg,he',hL,hh⟩ := S_half P z (fun x _ => hb x)
    (fun x => (hp x.2).trans (extn_eq z x.2))
  exact ⟨g,hg,he',hL,fun x hx => (hh x hx).atB P.ok.isOpen⟩

end Corner.Up

