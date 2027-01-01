module
public import Resonant.RootMotion.Signal

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

def regularRoots (F : ℝ → E k → E k) (r t : ℝ) :=
  {x ∈ zeros F r t | simple F t x}

def cap (F : ℝ → E k → E k) (r t : ℝ) : ℕ := if clean F r t then 0 else 2

/-- One common neighborhood of the singular roots, including the empty case. -/
def Mild (F : ℝ → E k → E k) (r t : ℝ) :=
  ∃ W : Set (E k), (∀ x ∈ zeros F r t, ¬simple F t x → W ∈ 𝓝 x) ∧
    ∀ᶠ s in 𝓝 t, (zeros F r s ∩ W).Finite ∧ (zeros F r s ∩ W).ncard ≤ cap F r t

lemma mild_of_clean (hc : clean F r t) : Mild F r t :=
  ⟨∅, fun x hx he => (he (hc x hx)).elim, by simp⟩

lemma Slice.finite (hs : Slice F r t) (hm : Mild F r t) : (zeros F r t).Finite := by
  obtain ⟨W,hW,hc⟩ := hm
  apply hs.compact.induction_on (p := Set.Finite) finite_empty
    (fun _ _ h hh => hh.subset h) (fun _ _ h h' => h.union h')
  intro x hx
  by_cases hg : simple F t x
  · obtain ⟨γ,hγ⟩ := hs.branch hx hg
    refine ⟨{x},?_,finite_singleton _⟩
    have he : ContinuousAt (fun y : E k => (t,y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [(he.eventually hγ.unique).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y h hy
    exact (h hy.2).trans hγ.starts
  exact ⟨_,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW x hx hg)),
    hc.self_of_nhds.1⟩

def continues (F : ℝ → E k → E k) (t : ℝ) (x : E k) : ℝ → E k :=
  if h : ∃ γ, Branch F t x γ then h.choose else fun _ => x

lemma Slice.continues (hs : Slice F r t) (hx : x ∈ regularRoots F r t) :
    Branch F t x (RootMotion.continues F t x) := by
  have h := hs.branch hx.1 hx.2
  rw [RootMotion.continues, dite_eq_left h]
  exact h.choose_spec

def traced (F : ℝ → E k → E k) (r t s : ℝ) :=
  (fun x => continues F t x s) '' regularRoots F r t

lemma Slice.traces (hs : Slice F r t) (hf : (regularRoots F r t).Finite) :
    ∀ᶠ s in 𝓝 t, traced F r t s ⊆ zeros F r s ∧
      (traced F r t s).ncard = (regularRoots F r t).ncard := by
  have ha : ∀ᶠ s in 𝓝 t, ∀ x ∈ regularRoots F r t, RootMotion.continues F t x s ∈ zeros F r s := by
    refine hf.eventually_all.mpr fun x hx => ?_
    have hγ := hs.continues hx
    have hl : ‖RootMotion.continues F t x t‖ < r := hγ.starts.symm ▸ hs.inside x hx.1
    filter_upwards [hγ.solves, hγ.cont.norm.eventually (gt_mem_nhds hl)] with s he hr
    exact ⟨hr.le,he⟩
  have hb : ∀ᶠ s in 𝓝 t, ∀ x ∈ regularRoots F r t, ∀ y ∈ regularRoots F r t,
      RootMotion.continues F t x s = RootMotion.continues F t y s → x = y := by
    refine hf.eventually_all.mpr fun x hx => hf.eventually_all.mpr fun y hy => ?_
    by_cases he : x = y
    · exact Eventually.of_forall fun _ _ => he
    have ha := hs.continues hx
    have hb := hs.continues hy
    have hh : RootMotion.continues F t x t - RootMotion.continues F t y t ≠ 0 := by
      rw [ha.starts,hb.starts]
      exact sub_ne_zero.mpr he
    filter_upwards [(ha.cont.sub hb.cont).eventually_ne hh] with s hs he
    exact (hs (sub_eq_zero.mpr he)).elim
  filter_upwards [ha,hb] with s hs hi
  exact ⟨image_subset_iff.mpr hs,InjOn.ncard_image (fun _ hx _ hy => hi _ hx _ hy)⟩

def number (F : ℝ → E k → E k) (r t : ℝ) := (zeros F r t).ncard
def base (F : ℝ → E k → E k) (r t : ℝ) := (regularRoots F r t).ncard

lemma Slice.bounds (hs : Slice F r t) (hm : Mild F r t) :
    ∀ᶠ s in 𝓝 t, base F r t ≤ number F r s ∧ number F r s ≤ base F r t + cap F r t := by
  have hf : (regularRoots F r t).Finite := (hs.finite hm).subset fun _ h => h.1
  obtain ⟨W,hW,hc⟩ := hm
  have hu : ∀ᶠ s in 𝓝 t, ∀ y ∈ zeros F r s, y ∈ traced F r t s ∨ y ∈ W := by
    apply hs.uniform
    intro x hx
    by_cases hg : simple F t x
    · filter_upwards [(hs.continues ⟨hx,hg⟩).unique] with p hp hz
      exact .inl ⟨x,⟨hx,hg⟩,(hp hz).symm⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hW x hx hg)] with p hp _
    exact .inr hp
  filter_upwards [hs.traces hf,hc,hu] with s ht hc hu
  have hl : zeros F r s ⊆ traced F r t s ∪ (zeros F r s ∩ W) :=
    fun y hy => (hu y hy).imp_right fun hw => ⟨hy,hw⟩
  have hfin : (traced F r t s ∪ (zeros F r s ∩ W)).Finite := (hf.image _).union hc.1
  unfold base number
  rw [← ht.2]
  exact ⟨ncard_le_ncard ht.1 (hfin.subset hl),
    (ncard_le_ncard hl hfin).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left hc.2 _))⟩

end Corner.RootMotion
