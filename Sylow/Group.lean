import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Nat.Prime.Basic

structure FinGroup (α : Type*) where
    finite : Fintype α
    mul : α → α → α
    one : α
    inv : α → α
    mul_assoc : ∀ (a b c : α), mul (mul a b) c = mul a (mul b c)
    mul_one : ∀ (a : α), mul a one = a
    one_mul : ∀ (a : α), mul one a = a
    mul_inv : ∀ (a : α), mul a (inv a) = one
    inv_mul : ∀ (a : α), mul (inv a) a = one

namespace FinGroup

theorem inv_one (G : FinGroup α) : G.inv G.one = G.one := by
    have h : G.mul (G.inv G.one) G.one = G.one := by
        apply G.inv_mul G.one
    rw [G.mul_one] at h
    exact h

theorem inv_unique_left (G : FinGroup α) : ∀ (a b : α), G.mul a b = G.one →  b = G.inv a := by
    intro a b h
    rw [← G.mul_inv a] at h
    have h2 : G.mul (G.inv a) (G.mul a b) =
        G.mul (G.inv a) (G.mul a (G.inv a)) := by
        rw [h]
    simp [← G.mul_assoc, G.inv_mul, G.one_mul] at h2
    exact h2

theorem inv_unique_right (G : FinGroup α) : ∀ (a b : α), G.mul a b = G.one →  a = G.inv b  := by
    intro a b h
    rw [← G.mul_inv a] at h
    have h2 : G.mul (G.mul a b) (G.inv b) =
        G.mul (G.mul a (G.inv a)) (G.inv b) := by
        rw [h]
    simp [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
    exact h2

theorem inv_inv (G : FinGroup α) : ∀ (a : α), G.inv (G.inv a) = a := by
    intro a
    apply Eq.symm
    apply inv_unique_left G (G.inv a)
    rw [G.inv_mul]

theorem inv_prod (G : FinGroup α) : ∀ (a b : α), G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
    intro a b
    apply Eq.symm
    apply inv_unique_right G (G.mul (G.inv b) (G.inv a)) (G.mul a b)
    simp [G.mul_assoc]
    simp [← G.mul_assoc, G.inv_mul, G.mul_one]

-- Align univ with standard Finset.univ using the Fintype instance from G
def univ (G : FinGroup α) : Finset α :=
  haveI := G.finite
  Finset.univ

def order (G : FinGroup α) := Finset.card (univ G)
end FinGroup

structure FinGroupHom (G : FinGroup α) (H : FinGroup β) where
    map : α → β
    is_hom : ∀ (a : α) (b : α), map (G.mul a b) = H.mul (map a) (map b)

structure FinGroupAction (G: FinGroup α) (β : Type*) where
    finite : Fintype β
    map : α → β → β
    one_act : ∀ (x : β), map G.one x = x
    is_assoc : ∀ (a b : α), ∀ (x : β),
                         map (G.mul a b) x = map a (map b x)

structure SubGroup (G : FinGroup α) where
    S : Finset α
    subset : S ⊆ G.univ
    one_member : G.one ∈ S
    mul_closed : ∀ (x y : α), x ∈ S → y ∈ S → G.mul x y ∈ S
    inv_closed : ∀ (x : α), x ∈ S → G.inv x ∈ S

namespace SubGroup
def order {G : FinGroup α} (H : SubGroup G) := H.S.card
end SubGroup

def Divides (a b : Nat) : Prop := ∃ (k : Nat), b = k * a

infixl:10 " | " => Divides

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ (a : Nat), Divides a p → (a = 1) ∨ (a = p)

def Coprime (a b : Nat) : Prop :=
¬ ∃ (c : Nat), (c ≠ 1) ∧ (Divides c a) ∧ (Divides c b)

structure SylowSize (G : FinGroup α) where
    p : Nat
    k : Nat
    m : Nat
    hpp : prime p
    hsize : G.order = p^k * m
    hmax : ¬ (p | m)
    hnz : 0 < p^k

namespace SylowSize
def n {G : FinGroup α} (Q : SylowSize G) : Nat := Q.p ^ Q.k
lemma divides {G : FinGroup α} (Q : SylowSize G) : Q.n | G.order := by
    unfold Divides
    unfold n
    use Q.m
    rewrite [Q.hsize]
    rw [Nat.mul_comm]
end SylowSize

namespace FinGroup
noncomputable def orbit (G : FinGroup α)(A : FinGroupAction G β) (x : β) : Finset β :=
    haveI : Fintype α := G.finite
    haveI : Fintype β := A.finite
    have : DecidableEq β := Classical.decEq β
    Finset.image (fun g => A.map g x) Finset.univ

noncomputable def all_orbits (G : FinGroup α)(A : FinGroupAction G β) : Finset (Finset β) :=
    haveI _ := A.finite
    haveI _ := G.finite
    haveI _ :  DecidableEq (Finset α) := Classical.decEq (Finset α)
    haveI _ :  DecidableEq (Finset β) := Classical.decEq (Finset β)
    Finset.image (fun x => G.orbit A x) Finset.univ

noncomputable def stab (G : FinGroup α)(A : FinGroupAction G β)(x : β) : SubGroup G :=
    haveI ha : Fintype α := G.finite
    have hb : DecidableEq β := Classical.decEq β
    {
        S := Finset.filter (fun g => A.map g x = x) Finset.univ
        subset := by
            intro g hg
            exact @Fintype.complete α G.finite g

        one_member := by
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ G.one
            rw [A.one_act]

        mul_closed := by
            intro a b h1 h2
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ (G.mul a b)
            rw [A.is_assoc]
            have a_stab := (Finset.mem_filter.mp h1).2
            have b_stab := (Finset.mem_filter.mp h2).2
            rw [b_stab]
            rw [a_stab]

        inv_closed := by
            intro a h
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ (G.inv a)
            have a_stab := (Finset.mem_filter.mp h).2
            have act_id : A.map (G.mul (G.inv a) a) x = x := by
                rw [G.inv_mul]
                rw [A.one_act]
            rw [A.is_assoc] at act_id
            rw [a_stab] at act_id
            exact act_id
    }

def left_mul (G : FinGroup α) : FinGroupAction G α :=
{
    finite := G.finite
    map := fun g x => G.mul g x
    one_act := by
        intro x
        apply G.one_mul
    is_assoc := by
        intro a b x
        apply G.mul_assoc
}

def left_mul_inj (G : FinGroup α)(g : α) : α ↪ α :=
{
    toFun := (G.left_mul.map g)
    inj' := by
        unfold Function.Injective
        unfold left_mul
        simp
        intro a1 a2 h
        -- h : G.mul g a1 = G.mul g a2
        -- |- a1 = a2
        calc
            a1 = G.mul G.one a1 := by rw [G.one_mul]
            _ = G.mul (G.mul (G.inv g) g) a1 := by rw [G.inv_mul]
            _ = G.mul (G.inv g) (G.mul g a1) := by rw [G.mul_assoc]
            _ = G.mul (G.inv g) (G.mul g a2) := by rw [h]
            _ = G.mul (G.mul (G.inv g) g) a2 := by rw [<- G.mul_assoc]
            _ = G.mul G.one a2 := by rw [<- G.inv_mul]
            _ = a2 := by rw [G.one_mul]
}


def conj (G : FinGroup α) : FinGroupAction G α :=
{
    finite := G.finite
    map := fun g x => G.mul (G.mul g x) (G.inv g)
    one_act := by
        intro x
        rw [FinGroup.inv_one]
        rw [G.one_mul]
        rw [G.mul_one]
    is_assoc := by
        intro a b x
        rw [FinGroup.inv_prod]
        simp [G.mul_assoc]
}

def coset (G : FinGroup α) : FinGroupAction G (Finset α) :=
{
    finite := by
        haveI ha : Fintype α := G.finite
        refine {elems := Finset.univ.powerset, complete := ?_}
        intro s
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_univ x
    map := fun g X => X.map (left_mul_inj G g)
    one_act := by
        intro X
        ext x
        simp [left_mul_inj, left_mul, G.one_mul]
    is_assoc := by
        intro a b X
        rewrite [X.map_map]
        simp [left_mul_inj]
        ext x
        simp [left_mul, G.mul_assoc]
}

theorem coset_card (G : FinGroup α)(X : Finset α) :
∀ (g : α), (G.coset.map g X).card = X.card := by
    intro g
    calc (G.coset.map g X).card = (X.map (left_mul_inj G g)).card := by rfl
         _ = X.card := by rw [X.card_map]

noncomputable def all_cosets (G : FinGroup α)(H : SubGroup G) :=
    haveI _ := G.finite
    haveI _ :  DecidableEq (Finset α) := Classical.decEq (Finset α)
    Finset.image (fun g => G.coset.map g H.S) Finset.univ

theorem all_cosets_mem (G : FinGroup α)(H : SubGroup G) :
∀ (g : α), G.coset.map g H.S ∈ G.all_cosets H := by
    intro g
    unfold all_cosets
    apply (@Finset.mem_image _ _ (Classical.decEq (Finset α))).mpr
    refine ⟨g, ?_⟩
    simp

noncomputable def index (G : FinGroup α)(H : SubGroup G) :=
    Finset.card (all_cosets G H)

def disjoint (A : Finset α)(B : Finset α) :=
    (∀ a ∈ A, a ∉ B) ∧ (∀ b ∈ B, b ∉ A)

theorem disj_to_Mathlib (A B : Finset α) : disjoint A B → Disjoint A B := by
    have : DecidableEq α := Classical.decEq α
    intro hab
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext x
    rw [Finset.mem_inter]
    simp [Finset.notMem_empty]
    intro ha
    exact hab.left x ha

structure Partition (α : Type*)(hα : Fintype α) where
    subsets : Finset (Finset α)
    cover : ∀ (g : α), ∃ (s : Finset α), (s ∈ subsets) ∧ g ∈ s
    disjoint : ∀ a ∈ subsets, ∀ b ∈ subsets, (a ≠ b → disjoint a b)

theorem partition_card (α : Type*)(hα : Fintype α) : ∀ (P : Partition α hα), (Finset.univ : Finset α).card  = P.subsets.sum Finset.card := by
    intro P
    have _ : DecidableEq α := Classical.decEq α
    have h_cover_union : Finset.univ = P.subsets.biUnion (fun s => s) := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
        exact P.cover g
    rw [h_cover_union]
    rw [Finset.card_biUnion]
    intro a ha b hb hab
    have disj := P.disjoint a ha b hb hab
    exact disj_to_Mathlib a b disj

theorem cosets_eq_if (G : FinGroup α) (H : SubGroup G) (g g' : α) : (G.mul (G.inv g') g) ∈ H.S → G.coset.map g H.S = G.coset.map g' H.S := by
    intro hyp
    ext x
    have h_subset (q r : α): G.mul (G.inv r) q ∈ H.S → (x ∈ G.coset.map q H.S → x ∈ G.coset.map r H.S) := by
        intro hqr hx
        unfold coset at hx
        simp at hx
        obtain ⟨ a, ha, ha2 ⟩ := hx
        unfold left_mul_inj at ha2
        dsimp at ha2
        unfold left_mul at ha2
        dsimp at ha2
        have h_calc : G.mul r (G.mul (G.inv r) (G.mul q a)) = x := by
            rw [← G.mul_assoc]
            rw [G.mul_inv]
            rw [G.one_mul]
            exact ha2
        let h := G.mul (G.inv r) (G.mul q a)
        have h_in_H : h ∈ H.S := by
            unfold h
            rw [← G.mul_assoc]
            exact H.mul_closed (G.mul (G.inv r) q) a hqr ha
        unfold coset
        simp
        use h
        refine ⟨ h_in_H, ?_ ⟩
        unfold left_mul_inj
        simp
        unfold left_mul
        simp
        rw [h_calc]
    constructor
    apply h_subset g g' hyp
    have h_inv : G.mul (G.inv g) g' ∈ H.S := by
        have h_inv_in_H : G.inv (G.mul (G.inv g') g) ∈ H.S := by
            exact H.inv_closed  (G.mul (G.inv g') g) hyp
        have h_eq_inv : G.mul (G.inv g) g' = G.inv (G.mul (G.inv g') g) := by
            rw [FinGroup.inv_prod]
            rw [FinGroup.inv_inv]
        rw [h_eq_inv]
        exact h_inv_in_H
    apply h_subset g' g h_inv


theorem lagrange {α : Type*}(G : FinGroup α) :
∀ (H : SubGroup G),  G.order = H.order * (index G H) := by
    intro H
    have hα : DecidableEq α := Classical.decEq α
    let cosets := all_cosets G H
    let partition : Partition α G.finite := {
        subsets := cosets,
        cover := by
            have _ : Fintype α := G.finite
            have _ : DecidableEq (Finset α) := Classical.decEq (Finset α)
            intro g
            let action := coset G
            use action.map g H.S
            constructor
            unfold cosets
            unfold all_cosets
            simp [Finset.mem_image]
            use g
            dsimp [action]
            dsimp [coset]
            unfold left_mul_inj
            rw [Finset.mem_map]
            use G.one
            constructor
            exact H.one_member
            simp
            dsimp [left_mul]
            rw [G.mul_one]
        disjoint := by
            intro a ha b hb hab
            have h_disj : ∀ A ∈ cosets, ∀ B ∈ cosets, (A ≠ B) → (∀ a' ∈ A, a' ∉ B) := by
                intro a ha b hb hab x hx
                unfold cosets at ha
                unfold all_cosets at ha
                simp at ha
                obtain ⟨ ga, hga ⟩ := ha
                unfold cosets at hb
                unfold all_cosets at hb
                simp at hb
                obtain ⟨ gb, hgb ⟩ := hb
                by_contra hxb
                have a_eq_b : a = b := by
                    rw [← hga, ← hgb]
                    apply cosets_eq_if G H ga gb
                    rw [← hga] at hx
                    dsimp [coset] at hx
                    rw [Finset.mem_map] at hx
                    obtain ⟨ h, h_in_H, h_act_a ⟩ := hx
                    dsimp [left_mul_inj] at h_act_a
                    dsimp [left_mul] at h_act_a
                    rw [← hgb] at hxb
                    dsimp [coset] at hxb
                    rw [Finset.mem_map] at hxb
                    obtain ⟨ hb, hb_in_H, hb_act_b ⟩ := hxb
                    dsimp [left_mul_inj] at hb_act_b
                    dsimp [left_mul] at hb_act_b
                    rw [← hb_act_b] at h_act_a
                    have h_calc : G.mul (G.inv gb) (G.mul ga h) =
                    G.mul (G.inv gb) (G.mul gb hb) := by rw [h_act_a]
                    conv_rhs at h_calc =>
                        rw [← G.mul_assoc]
                        rw [G.inv_mul]
                        rw [G.one_mul]
                    conv_lhs at h_calc =>
                        rw [← G.mul_assoc]
                    have h_calc2 : G.mul (G.mul (G.mul (G.inv gb) ga) h) (G.inv h) = G.mul hb (G.inv h) := by
                        rw [h_calc]
                    conv_lhs at h_calc2 =>
                        rw [G.mul_assoc]
                        rw [G.mul_inv]
                        rw [G.mul_one]
                    rw [h_calc2]
                    have h_inv_in_H : G.inv h ∈ H.S := by
                        exact H.inv_closed h h_in_H
                    exact H.mul_closed hb (G.inv h) hb_in_H h_inv_in_H
                contradiction
            constructor
            apply h_disj a ha b hb hab
            have hba : b ≠ a := by
                exact hab.symm
            apply h_disj b hb a ha hba
    }
    have h : G.order = (partition.subsets.sum Finset.card) := by
        unfold FinGroup.order
        unfold FinGroup.univ
        exact partition_card α G.finite partition
    have cosets_eq : partition.subsets.sum Finset.card = partition.subsets.sum (fun _ => H.S.card) := by
        have hc : ∀ x ∈ partition.subsets, Finset.card x = H.S.card := by
            intro x hx
            dsimp [partition] at hx
            unfold cosets at hx
            unfold all_cosets at hx
            simp [Finset.mem_image] at hx
            obtain ⟨ a, ha ⟩ := hx
            rw [← ha]
            apply coset_card G H.S a
        rw [Finset.sum_congr]
        rfl
        intro x hx
        exact hc x hx
    rw [cosets_eq, Finset.sum_const] at h
    rw [← SubGroup.order] at h
    rw [← index] at h
    simp at h
    rw [mul_comm] at h
    exact h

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

theorem lemma_1 {n p k m : ℕ} {α : Type*}
(G : FinGroup α)(hn : n = p^k*m)(hp : prime p)(hpm : ¬ Divides p m) :
True := by
    sorry

theorem sylow_1(G : FinGroup α)(Q : SylowSize G) :
∃ (H : SubGroup G), H.S.card = Q.n := by
    sorry

theorem sylow_2(G : FinGroup α)(H K : SubGroup G)(Q : SylowSize G) :
H.order = K.order → H.order = Q.n → ∃ (g : α), ∀ (h : α), h ∈ H.S → G.conj.map g h ∈ K.S := by
    intro hHK hHQ
    let Ω := G.all_cosets K
    have hΩm : Ω.card = Q.m := by
        apply Nat.mul_left_cancel (n := Q.n)
        · unfold SylowSize.n; exact Q.hnz
        · calc
              Q.n * Ω.card = K.order * Ω.card := by rw [<- hHK, hHQ]
              _ = K.order * (index G K) := by simp [Ω, index]
              _ = G.order := by rw [lagrange]
              _ = Q.p ^ Q.k * Q.m := by rw [Q.hsize]
              _ = Q.n * Q.m := by unfold SylowSize.n; rfl
    have hΩ : ¬ (Q.p | Ω.card) := by rw [hΩm]; exact Q.hmax
    let α' := {x : α // x ∈ H.S}
    -- lift H to a group in the natural way
    let HG : FinGroup α' := {
        finite := by apply Fintype.subtype (s := H.S); simp
        mul := fun h1 h2 => ⟨G.mul h1 h2, by apply H.mul_closed; simp; simp⟩
        one := ⟨G.one, H.one_member⟩
        inv := fun h => ⟨G.inv h, by apply H.inv_closed; simp⟩
        mul_assoc := by simp [G.mul_assoc]
        mul_one := by simp [G.mul_one]
        one_mul := by simp [G.one_mul]
        mul_inv := by simp [G.mul_inv]
        inv_mul := by simp [G.inv_mul]
    }
    have one_compat : ↑HG.one = G.one := by dsimp
    have mul_compat : ∀ (h1 h2 : α'), ↑(HG.mul h1 h2) = G.mul ↑h1 ↑h2 := by intro h1 h2; dsimp [mul]
    have inv_compat : ∀ (h : α'), ↑(HG.inv h) = G.inv ↑h := by intro h; dsimp [inv]
    have hHGOrd : HG.order = Q.n := by
        dsimp [order, univ, Finset.univ]
        calc
            (Fintype.elems (α := α')).card = Fintype.card α' := rfl
            _ = H.S.card := by simp [α']
            _ = Q.n := hHQ
    -- define left multiplication by HG on Ω
    let ω := {x : Finset α // x ∈ Ω}
    have hω : Fintype ω := by apply Fintype.subtype (s := Ω); simp
    let A : FinGroupAction HG ω := {
        finite := hω
        map := fun h gK => ⟨G.coset.map ↑h ↑gK, by
                                                dsimp [Ω]
                                                unfold FinGroup.all_cosets
                                                simp
                                                have hgK : ↑gK ∈ Ω := gK.2
                                                dsimp [Ω] at hgK
                                                unfold FinGroup.all_cosets at hgK
                                                simp [Finset.mem_image] at hgK
                                                obtain ⟨ g, hg ⟩ := hgK
                                                rw [← hg]
                                                use G.mul ↑h g
                                                rw [G.coset.is_assoc]
                                                  ⟩
        one_act := by
            intro x
            apply Subtype.ext
            simp
            rw [G.coset.one_act]
        is_assoc := by
            intro a b x
            apply Subtype.ext
            simp
            rw [G.coset.is_assoc]
    }
    let P := orbit_partition HG A (hβ := hω)
    have hSing : ∃ (x : ω), ({x} : Finset ω) ∈ P.subsets := by
            have orb_div_pk : ∀ p ∈ P.subsets, p.card | Q.n := by
                intro p hp
                unfold P at hp
                unfold orbit_partition at hp
                simp at hp
                unfold all_orbits at hp
                simp only [Finset.mem_image] at hp
                obtain ⟨ a, ha1, ha2 ⟩ := hp
                rw [← ha2]
                use (HG.stab A a).order
                rw [mul_comm]
                rw [<- hHGOrd]
                exact orbit_stab HG A a
            have omega_card : P.subsets.sum Finset.card = Ω.card := by
                rewrite [<- partition_card ω hω P]
                calc
                    _ = Fintype.card ω := rfl
                    _ = Ω.card := by simp [ω]
            have orb_one_or_div_p : ∀ p ∈ P.subsets, p.card = 1 ∨ (Q.p | p.card) := by
                intro p hp
                have h_div := orb_div_pk p hp
                simp [SylowSize.n] at h_div
                rw [or_iff_not_imp_left]
                intro h_neq_one
                have hp_prime : Nat.Prime Q.p := by
                    rw [Nat.prime_def_lt]
                    constructor
                    exact Q.hpp.1
                    intro m hm1 hm2
                    have hm_div : m | Q.p := by
                        unfold Divides
                        obtain ⟨ k, hk ⟩ := hm2
                        use k
                        rw [mul_comm]
                        exact hk
                    have m_neq_p : m ≠ Q.p := by omega
                    exact (Q.hpp.2 m hm_div).resolve_right m_neq_p
                have h_div' : p.card ∣ Q.p ^ Q.k := by
                    obtain ⟨ k, hk ⟩ := h_div
                    use k
                    rw [mul_comm]
                    exact hk
                have h_p_pow : ∃ i ≤ Q.k, p.card = Q.p ^ i := by
                    exact (Nat.dvd_prime_pow hp_prime).mp h_div'
                obtain ⟨ i, hi1, hi2 ⟩ := h_p_pow
                have i_neq_0 : i ≠ 0 := by
                    by_contra i_eq_zero
                    rw [i_eq_zero] at hi2
                    rw [Nat.pow_zero] at hi2
                    contradiction
                unfold Divides
                use Q.p ^ (i - 1)
                rw [hi2]
                rw [mul_comm]
                rw [← Nat.pow_succ']
                have h : (i - 1).succ = i := by omega
                rw [h]
            by_contra hc
            have orb_div_p : ∀ p ∈ P.subsets, Q.p | p.card := by
                intro p hp
                apply Or.elim (orb_one_or_div_p p hp) ?_ ?_
                · intro h
                  apply Finset.card_eq_one.mp at h
                  obtain ⟨a, h⟩ := h
                  have hcontra : ∃ x, {x} ∈ P.subsets := by
                      refine ⟨a, ?_⟩
                      rewrite [<- h]
                      exact hp
                  contradiction                  
                · intro h; exact h
            have p_div_omega : Q.p | Ω.card := by
                rewrite [<- omega_card]
                -- ⊢ Q.p | P.subsets.sum Finset.card
                apply (Finset.sum_induction Finset.card (fun n => Q.p | n) ?_ ?_ ?_)
                · -- ⊢ ∀ (a b : ℕ), (Q.p | a) → (Q.p | b) → (Q.p | a + b)
                  unfold Divides
                  intro a b ha hb
                  obtain ⟨k1, ha⟩ := ha
                  obtain ⟨k2, hb⟩ := hb
                  refine ⟨k1 + k2, ?_⟩
                  rewrite [ha, hb]
                  rw [Nat.right_distrib]
                · -- ⊢ Q.p | 0
                  unfold Divides
                  refine ⟨0, ?_⟩
                  rw [Nat.zero_mul]
                · exact orb_div_p
            contradiction
    obtain ⟨⟨co, hCo⟩, hSing'⟩ := hSing
    simp [Ω, all_cosets] at hCo
    obtain ⟨g, hCo'⟩ := hCo
    refine ⟨G.inv g, ?_⟩
    intro h hMem
    simp [conj]
    have hgh : G.mul h g ∈ co := by
        have hH : ∀ (h : H.S), A.map h ⟨ co, hCo ⟩  = co := by
            intro h
            unfold P at hSing'
            unfold orbit_partition at hSing'
            simp at hSing'
            unfold all_orbits at hSing'
            simp only [Finset.mem_image] at hSing'
            obtain ⟨ a, ha ⟩ := hSing'
            unfold FinGroup.orbit at ha
            simp at ha
            let : DecidableEq ω := Classical.decEq ω
            have ha_mem : a ∈ Finset.image (fun g => A.map g a) Finset.univ := by
                simp only [Finset.mem_image]
                use ⟨ G.one, H.one_member ⟩
                constructor
                simp only [Finset.mem_univ]
                rw [A.one_act]
            have ha_mem' : a ∈ ({⟨co, hCo⟩} : Finset ω) := by
                rw [← ha]
                exact ha_mem
            have ha_eq : a = (⟨co, hCo⟩ : ω) := by
                exact Finset.mem_singleton.mp ha_mem'
            rw [← ha_eq]
            have h_ha_mem : ↑(A.map h a) ∈ Finset.image (fun g => A.map g a) Finset.univ := by
                simp only [Finset.mem_image]
                use h
                constructor
                exact Finset.mem_univ h
                rfl

            have h_ha_mem' : A.map h a ∈ ({⟨co, hCo⟩} : Finset ω) := by
                rw [← ha]
                exact h_ha_mem
            have ha_eq : A.map h a = (⟨co, hCo⟩ : ω) := by
                exact Finset.mem_singleton.mp h_ha_mem'
            have ha_val := congrArg Subtype.val ha_eq
            exact ha_val
        have hh := hH ⟨ h, hMem ⟩
        dsimp [A] at hh
        rw [← hCo'] at hh
        rw [← G.coset.is_assoc] at hh
        have h_subset :  G.coset.map (G.mul h g) K.S ⊆ G.coset.map g K.S := Finset.subset_of_eq hh
        rw [← hCo']
        apply h_subset
        unfold FinGroup.coset
        simp
        use G.one
        constructor
        exact K.one_member
        unfold FinGroup.left_mul_inj
        simp
        unfold FinGroup.left_mul
        simp
        rw [G.mul_one]


    rewrite [<- hCo'] at hgh
    simp [coset, left_mul_inj, left_mul] at hgh
    obtain ⟨g', ⟨hg'k, hg'h⟩⟩ := hgh
    -- ⊢ G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) ∈ K.S
    have hFinal : G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) = g' := by calc
        G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) = G.mul (G.mul (G.inv g) h) g := by rw [inv_inv]
        _ = G.mul (G.inv g) (G.mul h g) := by rw [mul_assoc]
        _ = G.mul (G.inv g) (G.mul g g') := by rw [<- hg'h]
        _ = G.mul (G.mul (G.inv g) g) g' := by rw [<- mul_assoc]
        _ = G.mul G.one g' := by rw [inv_mul]
        _ = g' := by rw [one_mul]
    rewrite [hFinal]
    exact hg'k

theorem sylow_3(G : FinGroup α)(Q : SylowSize G)(S : Finset (Finset α)) :
(∀ (H : SubGroup G), H.S ∈ S ↔ H.order = Q.n) → (S.card | Q.m) ∧ ∃ (a : Nat), S.card = Q.p*a + 1 := by
    sorry

end FinGroup
