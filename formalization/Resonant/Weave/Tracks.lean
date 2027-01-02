module
public import Resonant.Weave.Remainder

@[expose] public noncomputable section
namespace Corner.Weave
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q : Field N} {ι κ X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

open Gauge OuterPath Lens Finset
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {θ : Line} {α : ℕ → ℝ} {Y Z : ℕ → Piece N} {h : ℝ}
variable {n l : ℕ}


structure Track (M : Setup N) where
  c : Sample.Path N
  member : c.base.d ∈ M.P.S
  dir : c.g ∈ M.P.Y c.base.d ∨ c.g = 0
  D : Set (E N)
  label : Label c.base.d D
  t : ℝ
  unit : |t| ≤ 1
  h : ℝ
  pos : 0 < h
  small : h ≤ 1

namespace Track
variable (p : Track M)
abbrev a := p.c.run p.t
def probe (hx : x ∈ p.c.base.d.closed) : Probe M :=
  ⟨⟨p.c,p.member,p.dir,p.t,p.unit,x,hx⟩,p.D,p.label,p.h,p.pos,p.small⟩

lemma regular (hf : Cost (id : Probe M → Probe M) L A f) :
    RefBuild.Regular p.c.base.d.closed p.h (f p.a p.D) := by
  intro x hx
  exact (hf.smooth (p.probe hx)).comp (f := fun z : ℝ × E N => (z.1,p.t,z.2))
    (p.h,x) (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma mixed (hf : Cost (id : Probe M → Probe M) L A f) (hx : x ∈ p.c.base.d.closed) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E N => f (p.c.run z.1.1) p.D z.1.2 z.2)
      ((p.t,p.h),x) :=
  (hf.smooth (p.probe hx)).comp (f := fun z : (ℝ × ℝ) × E N => (z.1.2,z.1.1,z.2))
    ((p.t,p.h),x) (contDiffAt_fst.snd.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd))

end Track

def NormalAt (M : Setup N) (f : Piece N) :=
  ∀ p : Track M, Neumann p.a.d (f p.a p.D p.h)

lemma Chosen.normal (H : Chosen M Y θ α) (hn : ∀ i, NormalAt M (Y i)) :
    NormalAt M (full Y θ α) := by
  intro p
  let G := fun i => term Y θ i (α i) p.a p.D
  have hg (i : ℕ) : Neumann p.a.d (G i p.h) := by
    intro x hx n hu
    have hs : x ∈ p.c.base.d.closed := frontier_subset_closure hx
    have h1 := ((at_x (p.regular (H.series (i+1)).1 x hs)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((at_x (p.regular (H.series i).1 x hs)).differentiableAt (by simp)).hasFDerivAt
    refine (DFunLike.congr_fun ((h1.sub h2).const_mul (θ (p.h/α i))).fderiv n).trans ?_
    simp [hn _ p _ hx _ hu]
  obtain ⟨m,hm⟩ := (H.local_fin p.pos).exists
  have he := congrFun (congrFun hm.self_of_nhds p.a) p.D
  change full Y θ α p.a p.D p.h = block Y θ α m p.a p.D p.h at he
  rw [he]
  intro x hx n hu
  have hs : x ∈ p.c.base.d.closed := frontier_subset_closure hx
  have hi (i) := ((at_x (p.regular (H.term_cost i) x hs)).differentiableAt (by simp)).hasFDerivAt
  have hg' := HasFDerivAt.sum (u := Finset.range m) (fun i _ => hi i)
  have hd := ((at_x (p.regular (H.series 0).1 x hs)).differentiableAt (by simp)).hasFDerivAt.add hg'
  simp only [block,Pi.add_apply,Finset.sum_apply]
  rw [hd.fderiv,add_apply,sum_apply,hn 0 p _ hx _ hu,zero_add]
  exact sum_eq_zero fun i _ => hg i _ hx _ hu

end Corner.Weave
