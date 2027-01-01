module
public import Resonant.Annulus.Term
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

/-- A stage can inspect the entire finite history but has no access to
future choices. This allows later estimates to be imposed at selection. -/
abbrev Condition := (j : ℕ) → (Fin j → ℕ) → ℕ → Prop

def Late (Q : Condition) := ∀ j s, ∀ᶠ i in atTop, Q j s i

def history (s : ℕ → ℕ) (j : ℕ) : Fin j → ℕ := fun i => s i

lemma diagonal {Q : Condition} (hq : Late Q) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, Q j (history s j) (s j) := by
  have he (j : ℕ) (s : Fin j → ℕ) : ∃ i, (∀ k, s k < i) ∧ Q j s i :=
    ((eventually_all.mpr fun k => eventually_gt_atTop (s k)).and (hq j s)).exists
  choose pick hn hnext using he
  let s : ℕ → ℕ := fun j => Nat.strongRecOn (motive := fun _ => ℕ) j
    (fun j f => pick j (fun i => f i.val i.isLt))
  have hs (j : ℕ) : s j = pick j (history s j) := by
    dsimp only [s]
    rw [Nat.strongRecOn_eq]
    rfl
  refine ⟨s,fun i j hij => ?_,fun j => (hs j).symm ▸ hnext j (history s j)⟩
  rw [hs j]
  exact hn j (history s j) ⟨i,hij⟩

lemma subseq_down {s : ℕ → ℕ} (hh : Down H) (hs : StrictMono s) :
    Down (H ∘ s) :=
  ⟨fun _ => hh.1 _,hh.2.1.comp_monotone hs.monotone,hh.2.2.comp hs.tendsto_atTop⟩

lemma subseq_flat {s : ℕ → ℕ} {e : ℕ → ℝ} (hs : StrictMono s) (hb : SeqFlat H e) :
    SeqFlat (H ∘ s) (e ∘ s) := by
  intro K hK
  obtain ⟨C,hc,h⟩ := hb K hK
  exact ⟨C,hc,hs.tendsto_atTop.eventually h⟩

def unit (i : ℕ) := (1/2:ℝ)^i

lemma unit_pos (i : ℕ) : 0 < unit i := by unfold unit; positivity

lemma geom : Summable unit :=
  summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

lemma total_unit : (∑' i, unit i) = 2 := by
  unfold unit
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def spacing (H : ℕ → ℝ) (J : ℕ) (a b ρ ε : ℝ) : Condition :=
  fun j s i => H i ≤ 1 ∧ b*H i < ρ ∧ 2*H i ≤ ε/4 * unit j ∧
    ∀ l : Fin j, H i < H (s l)^2 ∧ b*H i < a*H (s l) ∧
      2*H i ≤ H (s l)^(3*(J+l.val)) * unit j

lemma late_spacing (hh : Down H) (ha : 0 < a) (hr : 0 < ρ) (he : 0 < ε) (J : ℕ) (b : ℝ) :
    Late (spacing H J a b ρ ε) := by
  intro j s
  have ht (c : ℝ) : Tendsto (fun i => c*H i) atTop (𝓝 0) := by
    simpa using hh.2.2.const_mul c
  have hu := unit_pos j
  refine (hh.2.2.eventually (Iic_mem_nhds zero_lt_one)).and
    (((ht b).eventually (gt_mem_nhds hr)).and
      (((ht 2).eventually (Iic_mem_nhds (by positivity : 0 < ε/4 * unit j))).and
        (eventually_all.mpr fun l => ?_)))
  have hp := hh.1 (s l)
  exact (hh.2.2.eventually (gt_mem_nhds (pow_pos hp 2))).and
    (((ht b).eventually (gt_mem_nhds (mul_pos ha hp))).and
      ((ht 2).eventually (Iic_mem_nhds (mul_pos (pow_pos hp _) hu))))

end Corner.Annulus
