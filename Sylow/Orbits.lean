import Sylow.FinGroup
import Sylow.FinGroupAction
import Sylow.Lagrange

def Divides (a b : Nat) : Prop := ∃ (k : Nat), b = k * a

infixl:10 " | " => Divides

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ (a : Nat), Divides a p → (a = 1) ∨ (a = p)

def Coprime (a b : Nat) : Prop :=
¬ ∃ (c : Nat), (c ≠ 1) ∧ (Divides c a) ∧ (Divides c b)

namespace FinGroup
noncomputable def coset_to_orbit (G : FinGroup α)(A : FinGroupAction G β)(x : β)(S : Finset α) : β :=
    have hα : DecidableEq α := Classical.decEq α
    have hβ : DecidableEq β := Classical.decEq β
    let stab := G.stab A x
    if h : S ∈ G.all_cosets stab then
        have hg : ∃ g ∈ G.univ, G.coset.map g stab.S = S := by
             unfold all_cosets at h
             apply (@Finset.mem_image _ _ (Classical.decEq (Finset α)) _ _ _).mp
             unfold univ
             exact h
        A.map (Classical.choose hg) x
    else x

lemma coset_to_orbit_inj (G : FinGroup α)(A : FinGroupAction G β)(x : β) :
Set.InjOn (coset_to_orbit G A x) (↑(G.all_cosets (G.stab A x)) : Set (Finset α)) := by
    intro a ha b hb hab
    unfold coset_to_orbit at hab
    simp at hab
    simp at ha
    simp at hb
    rw [dite_eq_left ha, dite_eq_left hb] at hab
    have hga : ∃ g ∈ G.univ, G.coset.map g (G.stab A x).S = a := by
        unfold all_cosets at ha
        apply (@Finset.mem_image _ _ (Classical.decEq (Finset α)) _ _ _).mp
        unfold univ
        exact ha
    have hgb : ∃ g ∈ G.univ, G.coset.map g (G.stab A x).S = b := by
        unfold all_cosets at hb
        apply (@Finset.mem_image _ _ (Classical.decEq (Finset α)) _ _ _).mp
        unfold univ
        exact hb
    set ga := Classical.choose hga
    have ⟨hga_mem, hga_coset⟩ := Classical.choose_spec hga
    set gb := Classical.choose hgb
    have ⟨hgb_mem, hgb_coset⟩ := Classical.choose_spec hgb
    change A.map ga x = A.map gb x at hab
    rw [← hga_coset, ← hgb_coset]
    apply cosets_eq_if
    have h : A.map (G.inv gb) (A.map ga x) = A.map (G.inv gb) (A.map gb x) := by
        rw [hab]
    rw [← A.is_assoc] at h
    conv_rhs at h =>
        rw [← A.is_assoc]
    rw [G.inv_mul] at h
    rw [A.one_act] at h
    unfold FinGroup.stab
    simp
    exact h


lemma coset_to_orbit_image (G : FinGroup α)(A : FinGroupAction G β)(x : β)[DecidableEq β] :
Finset.image (G.coset_to_orbit A x) (G.all_cosets (G.stab A x)) = G.orbit A x := by
    ext a
    constructor
    · intro h
      apply Finset.mem_image.mp at h
      obtain ⟨_, ⟨haIn, haIm⟩⟩ := h
      rw [<- haIm]
      simp [coset_to_orbit, haIn, orbit]
    · intro h
      simp [orbit] at h
      obtain ⟨g, hg⟩ := h
      apply Finset.mem_image.mpr
      refine ⟨G.coset.map g (G.stab A x).S, ?_⟩
      constructor
      · exact all_cosets_mem G (G.stab A x) g
      · simp [coset_to_orbit, all_cosets_mem]
        generalize_proofs hg'
        set g' := Classical.choose hg' with hg''
        apply Classical.choose_spec at hg'
        rewrite [<- hg''] at hg'
        obtain ⟨_, hg'⟩ := hg'
        have hin : A.map (G.mul (G.inv g) g') x = x := by
            apply Finset.ext_iff.mp at hg'
            have hg'Mem : g' ∈ G.coset.map g' (G.stab A x).S := by
                simp [coset]
                refine ⟨G.one, ?_⟩
                constructor
                · exact (G.stab A x).one_member
                · simp [left_mul_inj, left_mul, G.mul_one]
            apply (hg' g').mp at hg'Mem
            simp [coset] at hg'Mem
            obtain ⟨b, ⟨hb, hgg'⟩⟩ := hg'Mem
            simp [left_mul_inj, left_mul] at hgg'
            simp [stab] at hb
            calc
                A.map (G.mul (G.inv g) g') x = A.map (G.mul (G.inv g) (G.mul g b)) x := by rw [<- hgg']
                _ = A.map (G.mul (G.mul (G.inv g) g) b) x := by rw [G.mul_assoc]
                _ = A.map (G.mul G.one b) x := by rw [G.inv_mul]
                _ = A.map b x := by rw [G.one_mul]
                _ = x := by rw [hb]
        -- ⊢ A.map g' x = a
        calc
            A.map g' x = A.map (G.mul G.one g') x := by rw [G.one_mul]
            _ = A.map (G.mul (G.mul g (G.inv g)) g') x := by rw [G.mul_inv]
            _ = A.map (G.mul g (G.mul (G.inv g) g')) x := by rw [G.mul_assoc]
            _ = A.map g (A.map (G.mul (G.inv g) g') x) := by rw [A.is_assoc]
            _ = A.map g x := by rw [hin]
            _ = a := by rw [hg]

theorem orbit_stab (G : FinGroup α)(A : FinGroupAction G β) :
∀ (x : β), G.order = (Finset.card (G.orbit A x))*(G.stab A x).order := by
    intro x
    rw [lagrange G (stab G A x)]
    rw [mul_comm]
    congr
    unfold index
    -- ⊢ (G.all_cosets (G.stab A x)).card = (G.orbit A x).card
    have hβ : DecidableEq β := Classical.decEq β
    rw [<- Finset.card_image_of_injOn (coset_to_orbit_inj G A x)]
    rw [coset_to_orbit_image]

theorem orbits_eq_if (G : FinGroup α)(A : FinGroupAction G β) : ∀ (a b : β), (∃ (x : β), x ∈ G.orbit A a ∧  x ∈ G.orbit A b) → (G.orbit A a) = (G.orbit A b) := by
    intro a b hx
    obtain ⟨ x, hx1, hx2 ⟩ := hx
    unfold FinGroup.orbit
    simp
    ext y
    simp only [Finset.mem_image]
    constructor
    intro h
    obtain ⟨ g, hg1, hg2 ⟩ := h
    unfold FinGroup.orbit at hx1
    simp at hx1
    obtain ⟨ p, hp ⟩ := hx1
    unfold FinGroup.orbit at hx2
    simp at hx2
    obtain ⟨ q, hq ⟩ := hx2
    use G.mul (G.mul g (G.inv p)) q
    constructor
    simp only [Finset.mem_univ]
    have p_inv_act : A.map (G.inv p) x = a := by
        have h_calc : A.map (G.inv p) (A.map p a) = A.map (G.inv p) x := by
            rw [hp]
        rw [← A.is_assoc] at h_calc
        rw [G.inv_mul] at h_calc
        rw [A.one_act] at h_calc
        apply Eq.symm
        exact h_calc
    rw [A.is_assoc]
    rw [hq]
    rw [A.is_assoc]
    rw [p_inv_act]
    exact hg2
    intro h
    obtain ⟨ g, hg1, hg2 ⟩ := h
    unfold FinGroup.orbit at hx1
    simp at hx1
    obtain ⟨ p, hp ⟩ := hx1
    unfold FinGroup.orbit at hx2
    simp at hx2
    obtain ⟨ q, hq ⟩ := hx2
    use G.mul (G.mul g (G.inv q)) p
    constructor
    simp only [Finset.mem_univ]
    have q_inv_act : A.map (G.inv q) x = b := by
        have h_calc : A.map (G.inv q) (A.map q b) = A.map (G.inv q) x := by
            rw [hq]
        rw [← A.is_assoc] at h_calc
        rw [G.inv_mul] at h_calc
        rw [A.one_act] at h_calc
        apply Eq.symm
        exact h_calc
    rw [A.is_assoc]
    rw [hp]
    rw [A.is_assoc]
    rw [q_inv_act]
    exact hg2


noncomputable def orbit_partition (G : FinGroup α)(A : FinGroupAction G β) : Partition β hβ :=
    let orbits := all_orbits G A
    have _ : DecidableEq (Finset β) := Classical.decEq (Finset β)
    let partition := {
        subsets := orbits,
        cover := by
            intro x
            unfold orbits
            unfold FinGroup.all_orbits
            use G.orbit A x
            constructor
            simp only [Finset.mem_image]
            use x
            constructor
            simp only [Finset.mem_univ]
            rfl
            unfold FinGroup.orbit
            simp
            use G.one
            rw [A.one_act]
        disjoint := by
            intro a ha b hb hab
            unfold disjoint
            constructor
            intro p hp
            unfold orbits at ha
            unfold FinGroup.all_orbits at ha
            have _ : DecidableEq (β) := Classical.decEq (β)
            simp only [Finset.mem_image] at ha
            obtain ⟨ q, hq, hq2 ⟩ := ha
            unfold orbits at hb
            unfold FinGroup.all_orbits at hb
            have _ : DecidableEq (β) := Classical.decEq (β)
            simp only [Finset.mem_image] at hb
            obtain ⟨ r, hr, hr2 ⟩ := hb
            by_contra
            have h_ex : ∃ (s : β), s ∈ (G.orbit A q) ∧ s ∈ (G.orbit A r) := by
                rw [← hq2] at hp
                rw [← hr2] at this
                use p
            have a_eq_b : a = b := by
                rw [← hq2]
                rw [← hr2]
                apply orbits_eq_if G A q r h_ex
            contradiction
            intro p hp
            unfold orbits at ha
            unfold FinGroup.all_orbits at ha
            have _ : DecidableEq (β) := Classical.decEq (β)
            simp only [Finset.mem_image] at ha
            obtain ⟨ q, hq, hq2 ⟩ := ha
            unfold orbits at hb
            unfold FinGroup.all_orbits at hb
            have _ : DecidableEq (β) := Classical.decEq (β)
            simp only [Finset.mem_image] at hb
            obtain ⟨ r, hr, hr2 ⟩ := hb
            by_contra
            have h_ex : ∃ (s : β), s ∈ (G.orbit A q) ∧ s ∈ (G.orbit A r) := by
                rw [← hq2] at this
                rw [← hr2] at hp
                use p
            have a_eq_b : a = b := by
                rw [← hq2]
                rw [← hr2]
                apply orbits_eq_if G A q r h_ex
            contradiction
    }
    partition
end FinGroup
