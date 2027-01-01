module
public import Resonant.Reference.Control

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {A₁ A₂ G : ℕ → Family N} {D : Set (E N)} {H : Coeff N}
namespace Layout
variable (P : Layout d)

def innerSet := {x ∈ d.closed | surfDist d x ≤ P.lo}
def middle := {x ∈ d.closed | P.lo ≤ surfDist d x ∧ surfDist d x ≤ P.hi}
def outerSet := {x ∈ d.closed | P.hi ≤ surfDist d x}

lemma covers : d.closed ⊆ P.innerSet ∪ P.middle ∪ P.outerSet := by
  intro x hx
  rcases le_total (surfDist d x) P.lo with h|h
  · exact Or.inl (Or.inl ⟨hx,h⟩)
  rcases le_total (surfDist d x) P.hi with hj|hj
  · exact Or.inl (Or.inr ⟨hx,h,hj⟩)
  exact Or.inr ⟨hx,hj⟩

lemma inner_compact (hd : Geometry d) : IsCompact P.innerSet :=
  hd.compact.inter_right (isClosed_le (surfDist_cont _) continuous_const)

lemma middle_compact (hd : Geometry d) : IsCompact P.middle :=
  hd.compact.inter_right ((isClosed_le continuous_const (surfDist_cont _)).inter
    (isClosed_le (surfDist_cont _) continuous_const))

lemma outer_compact (hd : Geometry d) : IsCompact P.outerSet :=
  hd.compact.inter_right (isClosed_le continuous_const (surfDist_cont _))

lemma on_inner : P.innerSet ⊆ region P.T := fun _ hx => hx.2.trans_lt (P.gap.trans P.high)
lemma on_middle : P.middle ⊆ region P.T := fun _ hx => hx.2.2.trans_lt P.high

lemma off_middle (hd : Geometry d) : P.middle ⊆ off d :=
  fun _ hx => past_off hx.1 ((P.pos hd).trans_le hx.2.1)

lemma off_outer (hd : Geometry d) : P.outerSet ⊆ off d :=
  fun _ hx => past_off hx.1 (((P.pos hd).trans P.gap).trans_le hx.2)

lemma rim_subset (hd : Geometry d) : rim d P.b ⊆ P.outerSet :=
  fun _ hx => ⟨hx.1,(P.rim_far hd hx).le⟩

lemma strip_inner (hd : Geometry d) (hx : x ∈ d.strip) : x ∈ P.innerSet := by
  have h := (strip_dist hd hx).trans P.small
  exact ⟨subset_closure (P.T.local_info _ (h.trans (P.gap.trans P.high))).1,h.le⟩

lemma far_compact (hd : Geometry d) : IsCompact (Far d P.b) := by
  have he : Far d P.b =
      {x ∈ d.closed | d.r₀ ≤ surfDist d x} ∩ {x | P.b ≤ bdryDist d x} := by
    ext x
    refine ⟨fun h => ⟨⟨h.1.1,le_of_not_gt ?_⟩,h.2⟩,fun h => ⟨⟨h.1.1,fun hz =>
      (strip_dist hd hz).not_ge h.1.2⟩,h.2⟩⟩
    intro hx
    have ht := P.T.local_info _ (hx.trans P.T.radius)
    exact h.1.2 ⟨_,ht.2.2.2.1,_,abs_lt.mp (ht.2.2.2.2.2.1.trans_lt hx),ht.2.2.2.2.1⟩
  rw [he]
  exact (hd.compact.inter_right (isClosed_le continuous_const (surfDist_cont _))).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))

def blend (x : E N) := if x ∈ region P.T then P.θ (P.T.ρ x) else 0

lemma blend_reg : Smooth (region P.T) P.blend := by
  intro x hx
  refine (P.smooth.contDiffAt.comp (f := P.T.ρ) x (coord_smooth P.T x hx)).congr_of_eventuallyEq ?_
  filter_upwards [(region_open P.T).eventually_mem hx] with y hy
  exact ite_eq_left hy

lemma blend_one (hx : x ∈ P.innerSet) : P.blend =ᶠ[𝓝 x] fun _ => 1 := by
  have hm := P.on_inner hx
  have ht := P.inner _ ((P.T.local_info _ hm).2.2.2.2.2.1.trans_le hx.2)
  filter_upwards [(region_open P.T).eventually_mem hm,
    (coord_smooth P.T _ hm).continuousAt.eventually ht] with y hy he
  rw [blend,ite_eq_left hy,he]

lemma blend_zero (hx : x ∈ P.outerSet) : P.blend =ᶠ[𝓝 x] 0 := by
  by_cases hm : x ∈ region P.T
  · have ht := P.outer _ (hx.2.trans (P.T.local_info _ hm).2.2.2.2.2.1.ge)
    filter_upwards [(region_open P.T).eventually_mem hm,
      (coord_smooth P.T _ hm).continuousAt.eventually ht] with y hy he
    rw [blend,ite_eq_left hy,he]; rfl
  have hg : P.hi < surfDist d x := P.high.trans_le (not_lt.mp hm)
  filter_upwards [(surfDist_cont d).continuousAt.eventually (lt_mem_nhds hg)] with y hy
  unfold blend
  split_ifs with hh
  · exact (P.outer _ ((le_of_lt hy).trans (P.T.local_info _ hh).2.2.2.2.2.1.ge)).eq_of_nhds
  rfl

lemma at_inner (f g : Family N) : Near P.innerSet f (splice P.blend f g) := by
  refine Eventually.of_forall fun t x hx => ?_
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
    (P.blend_one hx)] with ⟨u,y⟩ hy
  simp [joint,splice,fixed,show P.blend y = 1 from hy]

lemma at_outer (f g : Family N) : Near P.outerSet g (splice P.blend f g) := by
  refine Eventually.of_forall fun t x hx => ?_
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
    (P.blend_zero hx)] with ⟨u,y⟩ hy
  simp [joint,splice,fixed,show P.blend y = 0 from hy]

end Layout

end Corner.RefBuild
