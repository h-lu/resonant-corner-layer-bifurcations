module
public import Resonant.Branches.Observation
public import Resonant.Branches.Split

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

variable {V : ℝ → ℝ → Field N} {S : Set (ℝ × ℝ)}
    {Y Z : Line}

lemma compose_joint (hr : ContDiffAt ℝ ∞ Y t)
    (hv : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × E N => V z.1.1 z.1.2 z.2) ((t,Y t),x)) :
    joint B (fun u => V u (Y u)) t := by
  intro x hx
  exact (hv x hx).comp (f := fun z : ℝ × E N => ((z.1,Y z.1),z.2)) _
    ((contDiffAt_fst.prodMk (hr.comp (t,x) contDiffAt_fst)).prodMk contDiffAt_snd)

lemma transverse (he : Embeds B.d S V)
    (hy : ∀ᶠ t in 𝓝 b, (t,Y t) ∈ S ∧ ContDiffAt ℝ ∞ Y t)
    (hz : ∀ᶠ t in 𝓝 b, (t,Z t) ∈ S ∧ ContDiffAt ℝ ∞ Z t)
    (hv : Y b = Z b) (hn : deriv Y b ≠ deriv Z b) :
    ∃ x ∈ B.d.closed, deriv (fun t => V t (Y t) x) b ≠ deriv (fun t => V t (Z t) x) b := by
  obtain ⟨A,_,hs,F,g,hg⟩ := he
  refine different (B := B) (F := F) (g := g)
    (U := fun t => V t (Y t)) (V := fun t => V t (Z t))
    ?_ ?_ ?_ (hg _ (hs hy.self_of_nhds.1)).2.1.1 ?_ ?_ (congrArg (V b) hv) hn
  · exact hy.mono fun _ ht x hx => ((hg _ (hs ht.1)).1 x hx).2
  · exact hy.mono fun _ ht => compose_joint ht.2 fun _ hx => ((hg _ (hs ht.1)).1 _ hx).1
  · exact hz.mono fun _ ht => compose_joint ht.2 fun _ hx => ((hg _ (hs ht.1)).1 _ hx).1
  · exact hy.mono fun _ ht => (hg _ (hs ht.1)).2.1.2
  exact hz.mono fun _ ht => (hg _ (hs ht.1)).2.1.2

def rootSet (f : Line) (r : ℝ) : Set (ℝ × ℝ) := {z | |z.1| ≤ r ∧ z.2^2 = -f z.1}

lemma one_crossing (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0)
    (he : Embeds B.d (rootSet f r) V) : OneCrossing B.d r f V := by
  obtain ⟨Y,Z,hs,hY,hZ,hn⟩ := cross h hb hf
  refine ⟨b,hb.inside,hf,hb.critical,h.negative hb.inside.le,
    fun t ht ht' => (hb.strict t ht ht').trans_eq hf,Y,Z,hs,hn,
    transverse (B := B) he ?_ ?_ (hY.trans hZ.symm) hn⟩
  · filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds hb.inside)] with t ht
    exact ⟨⟨ht,((hs t ht).2.2 _).mpr (.inl rfl)⟩,(hs t ht).1⟩
  filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds hb.inside)] with t ht
  exact ⟨⟨ht,((hs t ht).2.2 _).mpr (.inr rfl)⟩,(hs t ht).2.1⟩

end Corner.Turning
