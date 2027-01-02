module
public import Resonant.Reference.Terminal
public import Resonant.Reference.ModeBounds
public import Resonant.Reference.Perturb
public import Resonant.Physical.Domain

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

def off (d : Data N) := {x ∈ d.closed | d.q x ≠ 0}
def core (d : Data N) := {x ∈ d.Ω | d.q x ≠ 0}

lemma core_open (hd : Geometry d) : IsOpen (core d) :=
  isOpen_iff_mem_nhds.mpr fun x hx => (hd.isOpen.eventually_mem hx.1).and
    ((hd.gap_smooth x (subset_closure hx.1)).continuousAt.eventually_ne hx.2)

lemma core_off (d : Data N) : core d ⊆ off d := fun _ hx => ⟨subset_closure hx.1,hx.2⟩

lemma off_dense (hd : Geometry d) : off d ⊆ closure (core d) := by
  intro x hx
  have hh := (hd.gap_smooth x hx.1).continuousAt.eventually_ne hx.2
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨z,⟨hz,he⟩,hu⟩ := mem_closure_iff_nhds.mp hx.1 _ (inter_mem hs hh)
  exact ⟨z,hz,hu,he⟩

lemma smooth_m (hd : Geometry d) : Smooth (off d) d.m := by
  have ht : Smooth (off d) d.q := fun _ hx => hd.gap_smooth _ hx.1
  exact fun _ hx => (hd.mean_smooth _ hx.1).add (off_abs ht (fun _ hx => hx.2) _ hx)

structure Phase (d : Data N) (γ ρ δ : Field N) : Prop where
  mass : Positive (off d) γ
  scale : Smooth (off d) ρ
  defect : Smooth (off d) δ
  nonneg : ∀ x ∈ off d, 0 ≤ ρ x
  square : ∀ x ∈ off d, (γ x)^2 = 2 * |d.q x|
  eikonal : ∀ x ∈ off d, speedSq ρ x = (γ x)^2 + δ x * ρ x

structure RangeData (d : Data N) (K : Set (E N)) (L : ℝ) (ρ : Field N) : Prop where
  sub : K ⊆ off d
  compact : IsCompact K
  nonneg : 0 ≤ L
  upper : L ≤ 3/2
  test : ∀ Y, Packet (off d) Y → Est K L 0 (scan expo ρ Y)

lemma Phase.range (h : Phase d γ ρ δ) (hk : K ⊆ off d) (hc : IsCompact K) :
    RangeData d K expo ρ :=
  ⟨hk,hc,expo_pos.le,le_rfl,fun _ hy => hy.sample_est hk hc
    (fun _ hx => h.scale _ (hk hx)) (fun _ hx => h.nonneg _ (hk hx)) expo_pos⟩

lemma flat_range (hk : K ⊆ off d) (hc : IsCompact K)
    (he : ∀ x ∈ K, ρ =ᶠ[𝓝 x] fun _ => 1) : RangeData d K 0 ρ :=
  ⟨hk,hc,le_rfl,by norm_num,fun _ hy => hy.constant_est hk hc he _⟩

lemma eps_est (K : Set (E N)) (L : ℝ) : Est K L expo (fun h _ => eps h) :=
  hpwr_est _ _ _

lemma eps_pow (K : Set (E N)) (L : ℝ) (l : ℕ) :
    Est K L ((l:ℝ)+3) (fun h _ => eps h ^ (l+2)) :=
  (est_pow (e := eps) (eps_est K L) (l+2)).lower
    (by unfold expo; push_cast; linarith [(show (0:ℝ) ≤ l by positivity)])

def bulk (d : Data N) (ρ : Field N) (W : Coeff N) (l : ℕ) : Family N :=
  fun h => partialOuter d.m ρ W l (eps h)

def headTerm (q ρ : Field N) : Family N :=
  fun h x => eps h * q x * Real.exp (-(ρ x / eps h))

lemma Outer.bulk_steps (hw : Outer (off d) γ ρ δ d.m q W) (ht : RangeData d K L ρ)
    (l : ℕ) : Est K L (l+3) (bulk d ρ W (l+1) - bulk d ρ W l) := by
  exact ((eps_pow K L l).times (ht.test _ (hw.packet (l+1))) (c := l+3) (by simp)).congr
    (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => by
      simp [bulk,partial_next,scan,eps])

lemma Outer.bulk_est (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (ht : RangeData d K L ρ) (l : ℕ) : Est K L 0 (bulk d ρ W l) := by
  have he := ((fixed_est ht.compact (p := d.m) fun _ hx =>
    smooth_m hd _ (ht.sub hx)).loss ht.nonneg)
  exact he.plus ((eps_est K L).times (est_trunc (e := eps) (eps_est K L) expo_pos.le
    (A := fun i => scan expo ρ (W i)) (fun i => ht.test _ (hw.packet i)) l)
    (by simp [expo_pos.le]))

lemma Outer.correction_est (hw : Outer (off d) γ ρ δ d.m q W) (hp : Phase d γ ρ δ)
    (ht : RangeData d K L ρ) (l : ℕ) : Est K L (l+3) (correction γ ρ W l) :=
  (eps_pow K L l).times (ht.test _ ((hw.packet l).terminal hp.mass hp.scale)) (by simp)

lemma Outer.left_est (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ) :
    Est K L 0 (fun h => outerLeft ρ δ d.m W l (eps h)) := by
  have he := est_top (e := eps) (eps_est K L) expo_pos.le (A := fun i => scan expo ρ (W i))
    (fun i => ht.test _ (hw.packet i)) l
  have hf := Packet.forcing (W := W) (j := l) hp.scale hp.defect (smooth_m hd)
    (fun i _ => hw.packet i)
  exact (((eps_est K L).times he (c := 0) (by simp [expo_pos.le])).minus
    (ht.test _ hf)).minus ((eps_est K L).times (ht.test _ (hw.packet l).slow)
      (by simp [expo_pos.le]))

end Corner.RefBuild
